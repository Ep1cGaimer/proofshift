"""Runs real Python functions for the crew: one JSON request per line in, one answer per line out.

A slot is one copy of the source folder. Old and new code sit in two slots of the same process, so
they can be timed side by side.
"""

from __future__ import annotations

import atexit
import gc
import importlib
import json
import re
import signal
import sys
import tempfile
import time
import tracemalloc
import types
from pathlib import Path
from typing import Any

from nightlemma.codec import decode, encode

KINDS = (
    ((ZeroDivisionError,), "zeroDiv"),
    ((KeyError,), "key"),
    ((IndexError,), "index"),
    ((ValueError, OverflowError), "value"),
)


def failure(error: Exception) -> dict[str, str]:
    for types, kind in KINDS:
        if isinstance(error, types):
            return {"err": kind}
    if NAMED and not isinstance(error, (RecursionError, MemoryError)):
        return {"err": f"other:{type(error).__name__}"}
    return {"crash": f"{type(error).__name__}: {error}"[:300]}


# In a big repo, errors that aren't one of the four kinds go by the name of their class.
NAMED = False


def shared_parts(result: Any, args: list[Any]) -> list[str]:
    """Which lists and dictionaries inside the result are the very objects that were passed in, and where."""

    def parts(value: Any, path: str) -> list[tuple[str, Any]]:
        found = [(path, value)] if isinstance(value, (list, dict)) else []
        if isinstance(value, (list, tuple)):
            for i, item in enumerate(value):
                if isinstance(item, (list, tuple, dict)):
                    found += parts(item, f"{path}.{i}")
        elif isinstance(value, dict):
            for key, item in value.items():
                if isinstance(item, (list, tuple, dict)):
                    found += parts(item, f"{path}.{key}")
        return found

    given = {id(v): p for i, a in enumerate(args) for p, v in reversed(parts(a, str(i)))}
    return sorted(f"{p}={given[id(v)]}" for p, v in parts(result, "result") if id(v) in given)


class Slot:
    says: list[str] = []  # functions that only write a warning. What they are given is part of the answer.

    def say(self, *args: Any, **named: Any) -> None:
        self.said.append(" | ".join([*map(str, args), *(f"{k}={v}" for k, v in named.items())]))

    def __init__(self, request: dict[str, Any]) -> None:
        names = [Path(f).stem for f in request["files"]]
        for name in names:
            sys.modules.pop(name, None)
        sys.path.insert(0, request["dir"])
        importlib.invalidate_caches()
        try:
            self.modules = [importlib.import_module(name) for name in names]
        finally:
            sys.path.pop(0)
            for name in names:
                sys.modules.pop(name, None)
        self.structs = request["structs"]
        self.types = request["types"]
        self.ret = request["ret"]
        self.function = self.find(request["target"])

    def find(self, name: str) -> Any:
        for module in self.modules:
            if getattr(getattr(module, name, None), "__module__", None) == module.__name__:
                return getattr(module, name)
        raise LookupError(name)

    def build(self, name: str, fields: dict[str, Any]) -> Any:
        return self.find(name)(**fields)

    def ready(self, wire: list[Any], domain: str | None) -> list[Any]:
        return self.args(wire)

    def args(self, wire: list[Any]) -> list[Any]:
        return [decode(v, t, self.structs, self.build) for v, t in zip(wire, self.types, strict=True)]

    def call(self, wire: list[Any]) -> dict[str, Any]:
        args = self.args(wire)
        self.said: list[str] = []
        try:
            result = self.function(*args)
        except Exception as error:  # the kind of failure is the answer
            return failure(error)
        if [encode(a, t, self.structs, strict=True) for a, t in zip(args, self.types, strict=True)] != wire:
            return {"crash": "the function changed its arguments"}
        if self.says:
            result = (result, self.said)
        answer = {"ok": encode(result, self.ret, self.structs, strict=True)}
        if NAMED:
            answer["shared"] = shared_parts(result, args)
        return answer


class TooLong(BaseException):
    pass


def too_long(*_: Any) -> None:
    raise TooLong


class RepoSlot(Slot):
    """One version of one module of a big package. Its text runs in a fresh module; everything it imports is the package's own."""

    def __init__(self, request: dict[str, Any]) -> None:
        global NAMED
        NAMED = True
        sys.set_int_max_str_digits(0)
        if request["root"] not in sys.path:
            sys.path.insert(0, request["root"])
        importlib.import_module(request["package"])
        module = importlib.import_module(request["module"])
        fresh = types.ModuleType(module.__name__)
        fresh.__dict__.update({k: v for k, v in module.__dict__.items() if k.startswith("__")})
        # The text gets a file of its own, because some code reads its own source: TorchScript compiles functions from it.
        with tempfile.NamedTemporaryFile("w", suffix=".py", prefix=f"{Path(module.__file__ or 'module').stem}-", delete=False) as file:
            file.write(request["text"])
        atexit.register(Path(file.name).unlink, missing_ok=True)
        exec(compile(request["text"], file.name, "exec"), fresh.__dict__)  # noqa: S102 - the code under test
        self.fresh = fresh
        self.structs = request["structs"]
        self.types = request["types"]
        self.ret = request["ret"]
        self.function = getattr(fresh, request["target"])
        self.limit = 0.0
        self.says = request.get("says") or []
        for name in self.says:
            setattr(fresh, name, self.say)

    def call(self, wire: list[Any]) -> dict[str, Any]:
        """Some inputs that no caller would give make a function run for ever, so a call can have a time limit."""
        if not self.limit:
            return super().call(wire)
        signal.setitimer(signal.ITIMER_REAL, self.limit)
        try:
            return super().call(wire)
        except TooLong:
            return {"crash": f"no answer after {self.limit} s"}
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)

    def ready(self, wire: list[Any], domain: str | None) -> list[Any]:
        """Arguments for a measurement. Warnings go nowhere then. In another domain than ZZ, the numbers inside the lists are of that domain."""
        for name in self.says:
            setattr(self.fresh, name, lambda *_, **__: None)
        args = self.args(wire)
        if domain is None:
            return args
        other = getattr(importlib.import_module("sympy.polys.domains"), domain)

        def turn(value: Any) -> Any:
            return [other(v) if type(v) is int else turn(v) for v in value] if isinstance(value, list) else tuple(map(turn, value)) if isinstance(value, tuple) else value

        return [other if t == "ZZ" else turn(a) for a, t in zip(args, self.types, strict=True)]

    def build(self, name: str, fields: dict[str, Any]) -> Any:
        if name == "ZZ":
            return importlib.import_module("sympy.polys.domains").ZZ
        return super().build(name, fields)


class Oracle:
    def __init__(self, request: dict[str, Any]) -> None:
        self.space = {name: importlib.import_module(name) for name in request["imports"]}
        if request.get("space"):
            sys.path.insert(0, request["dir"])
            for name, where in request["space"].items():
                module, _, attribute = where.partition(":")
                self.space[name] = getattr(importlib.import_module(module), attribute) if attribute else importlib.import_module(module)
        self.specs = {}
        self.structs = request.get("structs") or {}
        for spec in request["externs"]:
            source = re.sub(r"\$(\d)", r"arg\1", spec["pattern"])
            names = ", ".join(f"arg{i + 1}" for i in range(len(spec["args"])))
            self.specs[spec["name"]] = (spec, eval(f"lambda {names}: {source}", self.space))  # noqa: S307 - our own config

    def ask(self, name: str, wire: list[Any]) -> dict[str, Any]:
        if name in self.specs:
            spec, function = self.specs[name]
            args = [decode(v, t, self.structs) for v, t in zip(wire, spec["args"], strict=True)]
            ret = spec["ret"]
        else:
            function, types, ret = self.builtin(name, len(wire))
            args = [decode(v, t, {}) for v, t in zip(wire, types, strict=True)]
        try:
            return {"ok": encode(function(*args), ret, self.structs, strict=True)}
        except Exception as error:
            return failure(error)

    @staticmethod
    def builtin(name: str, count: int) -> tuple[Any, list[Any], Any]:
        floats = ["list", "float"]
        if name.startswith("py:"):
            return (lambda x: format(x, name[3:])), ["float"], "str"
        if name == "round" and count == 2:
            return (lambda x, digits: float(round(x, digits))), ["float", "int"], "float"
        return {
            "intDiv": (lambda a, b: a / b, ["int", "int"], "float"),
            "sum": (lambda xs: float(sum(xs)), [floats], "float"),
            "sorted": (sorted, [floats], floats),
            "int": (int, ["float"], "int"),
            "round": (round, ["float"], "int"),
        }[name]


def trial(slot: Slot, cases: list[list[Any]], seconds: float, domain: str | None) -> list[bool]:
    """On which inputs the function gives a value in time."""
    signal.signal(signal.SIGALRM, too_long)
    out = []
    for case in cases:
        signal.setitimer(signal.ITIMER_REAL, seconds)
        try:
            slot.function(*slot.ready(case, domain))
            out.append(True)
        except (Exception, TooLong):
            out.append(False)
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
    return out


def memory(old: Slot, again: Slot, new: Slot, cases: list[Any]) -> dict[str, Any]:
    """The peak of every call, and what is still allocated after all calls. `again` is a fresh copy of the original."""

    def in_use() -> int:
        gc.collect()
        return tracemalloc.get_traced_memory()[0]

    def grow(slot: Slot) -> int:
        """What the first calls leave behind, such as a cache."""
        prepared = [slot.ready(c, d) for c, d in cases]
        before = in_use()
        for args in prepared:
            slot.function(*args)
        return in_use() - before

    def peak(slot: Slot, args: list[Any]) -> int:
        found = []
        slot.function(*args)
        for _ in range(3):
            before = in_use()
            tracemalloc.reset_peak()
            result = slot.function(*args)
            found.append(tracemalloc.get_traced_memory()[1] - before)
            del result
        return min(found)

    for case, domain in cases * 2:  # fill the caches that belong to the rest of the code
        old.function(*old.ready(case, domain))
    tracemalloc.start()
    try:
        lasting = [grow(again), grow(new)]
        return {"lasting": lasting, "peaks": [[peak(slot, slot.ready(c, d)) for slot in (old, new)] for c, d in cases]}
    finally:
        tracemalloc.stop()


def bench(old: Slot, new: Slot, cases: list[list[Any]], rounds: int, floor_ms: float, fine: int = 1, domain: str | None = None) -> list[list[int]]:
    """Time both versions in turn. Each round gives [old, new] for the same work, in nanoseconds divided by `fine`."""
    work = [(slot.function, [slot.ready(c, domain) if fine > 1 else slot.args(c) for c in cases]) for slot in (old, new)]

    def once(index: int, repeat: int) -> int:
        function, prepared = work[index]
        start = time.perf_counter_ns()
        for _ in range(repeat):
            for args in prepared:
                function(*args)
        return time.perf_counter_ns() - start

    once(0, 1), once(1, 1)
    slowest = max(once(0, 1), once(1, 1), 1)
    repeat = max(1, int(floor_ms * 1e6 / slowest) + 1)
    if fine > 1:  # one input of many: at most about two seconds, and at least 15 rounds
        rounds = min(rounds, max(15, int(1e9 / slowest)))
    samples: list[list[int]] = []
    gc.collect()
    gc.disable()
    try:
        for number in range(rounds):
            order = (0, 1) if number % 2 == 0 else (1, 0)
            taken = [0, 0]
            for index in order:
                taken[index] = once(index, repeat) * fine // repeat
            samples.append(taken)
            if fine == 1 or number % 20 == 19:
                gc.collect()
    finally:
        gc.enable()
    return samples


def main() -> None:
    slots: dict[str, Slot] = {}
    oracle: Oracle | None = None
    out = sys.stdout
    sys.stdout = sys.stderr
    sys.set_int_max_str_digits(0)
    for line in sys.stdin:
        request = json.loads(line)
        try:
            kind = request["op"]
            answer: Any
            if kind == "load":
                slots[request["slot"]] = RepoSlot(request) if "module" in request else Slot(request)
                answer = True
            elif kind == "oracle":
                oracle = Oracle(request)
                answer = True
            elif kind == "calls":
                slot = slots[request["slot"]]
                if isinstance(slot, RepoSlot):
                    slot.limit = request.get("limit", 0.0)
                    signal.signal(signal.SIGALRM, too_long)
                answer = [slot.call(c) for c in request["cases"]]
            elif kind == "ask":
                assert oracle is not None
                answer = oracle.ask(request["name"], request["args"])
            elif kind == "trial":
                answer = trial(slots["old"], request["cases"], request["seconds"], request["domain"])
            elif kind == "memory":
                answer = memory(slots["old"], slots["again"], slots["new"], request["cases"])
            else:
                answer = bench(slots["old"], slots["new"], request["cases"], request["rounds"], request["floor_ms"], request.get("fine", 1), request.get("domain"))
            reply = {"answer": answer}
        except Exception as error:
            reply = {"error": f"{type(error).__name__}: {error}"[:600]}
        out.write(json.dumps(reply) + "\n")
        out.flush()


if __name__ == "__main__":
    main()
