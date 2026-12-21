"""Runs real Python functions for the crew: one JSON request per line in, one answer per line out.

A slot is one copy of the source folder. Old and new code sit in two slots of the same process, so
they can be timed side by side.
"""

from __future__ import annotations

import gc
import importlib
import json
import re
import sys
import time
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
    return {"crash": f"{type(error).__name__}: {error}"[:300]}


class Slot:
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

    def args(self, wire: list[Any]) -> list[Any]:
        return [decode(v, t, self.structs, self.build) for v, t in zip(wire, self.types, strict=True)]

    def call(self, wire: list[Any]) -> dict[str, Any]:
        args = self.args(wire)
        try:
            result = self.function(*args)
        except Exception as error:  # the kind of failure is the answer
            return failure(error)
        if [encode(a, t, self.structs) for a, t in zip(args, self.types, strict=True)] != wire:
            return {"crash": "the function changed its arguments"}
        return {"ok": encode(result, self.ret, self.structs)}


class Oracle:
    def __init__(self, request: dict[str, Any]) -> None:
        self.space = {name: importlib.import_module(name) for name in request["imports"]}
        self.specs = {}
        for spec in request["externs"]:
            source = re.sub(r"\$(\d)", r"arg\1", spec["pattern"])
            names = ", ".join(f"arg{i + 1}" for i in range(len(spec["args"])))
            self.specs[spec["name"]] = (spec, eval(f"lambda {names}: {source}", self.space))  # noqa: S307 - our own config

    def ask(self, name: str, wire: list[Any]) -> dict[str, Any]:
        if name in self.specs:
            spec, function = self.specs[name]
            args = [decode(v, t, {}) for v, t in zip(wire, spec["args"], strict=True)]
            ret = spec["ret"]
        else:
            function, types, ret = self.builtin(name, len(wire))
            args = [decode(v, t, {}) for v, t in zip(wire, types, strict=True)]
        try:
            return {"ok": encode(function(*args), ret, {})}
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


def bench(old: Slot, new: Slot, cases: list[list[Any]], rounds: int, floor_ms: float) -> list[list[int]]:
    """Time both versions in turn. Each round gives [old, new] in nanoseconds for the same work."""
    work = [(slot.function, [slot.args(c) for c in cases]) for slot in (old, new)]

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
    samples = []
    gc.collect()
    gc.disable()
    try:
        for number in range(rounds):
            order = (0, 1) if number % 2 == 0 else (1, 0)
            taken = [0, 0]
            for index in order:
                taken[index] = once(index, repeat) // repeat
            samples.append(taken)
            gc.collect()
    finally:
        gc.enable()
    return samples


def main() -> None:
    slots: dict[str, Slot] = {}
    oracle: Oracle | None = None
    out = sys.stdout
    sys.stdout = sys.stderr
    for line in sys.stdin:
        request = json.loads(line)
        try:
            kind = request["op"]
            answer: Any
            if kind == "load":
                slots[request["slot"]] = Slot(request)
                answer = True
            elif kind == "oracle":
                oracle = Oracle(request)
                answer = True
            elif kind == "calls":
                answer = [slots[request["slot"]].call(c) for c in request["cases"]]
            elif kind == "ask":
                assert oracle is not None
                answer = oracle.ask(request["name"], request["args"])
            else:
                answer = bench(slots["old"], slots["new"], request["cases"], request["rounds"], request["floor_ms"])
            reply = {"answer": answer}
        except Exception as error:
            reply = {"error": f"{type(error).__name__}: {error}"[:600]}
        out.write(json.dumps(reply) + "\n")
        out.flush()


if __name__ == "__main__":
    main()
