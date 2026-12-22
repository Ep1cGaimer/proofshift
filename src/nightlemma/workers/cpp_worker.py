"""Runs real C++ functions for the crew: one JSON request per line in, one answer per line out.

Every version of the code is compiled twice. The checked build stops at undefined behaviour and
says so. The fast build is what gets timed, and it must give the same answers.
"""

from __future__ import annotations

import ctypes
import json
import math
import subprocess
import sys
from pathlib import Path
from typing import Any

from nightlemma.codec import float_hex, hex_float

HERE = Path(__file__).resolve().parent
COMMON = ["clang++", "-std=c++20", "-Wno-everything", "-shared", "-fPIC", "-ffp-contract=off", "-fvisibility=hidden", "-Wl,-Bsymbolic", "-I", str(HERE)]
CHECKED = ["-O1", "-D_GLIBCXX_ASSERTIONS", "-fsanitize=signed-integer-overflow,integer-divide-by-zero,shift,float-cast-overflow,null,bounds,return,unreachable,vla-bound", "-fsanitize-trap=all"]  # fmt: skip
FAST = ["-O2", "-DNDEBUG"]


def cpp_type(t: Any, space: str) -> str:
    if isinstance(t, str):
        return {"i32": "int", "i64": "long", "u32": "unsigned", "u64": "unsigned long", "float": "double", "bool": "bool", "str": "std::string"}[t]
    return f"{space}::{t[1]}"


def unit(request: dict[str, Any]) -> str:
    """The project's files, then code that carries values in and out."""
    space = request["space"]
    out = [f'#include "{f}"' for f in request["files"]] + ['#include "wire.hpp"', "namespace nl_wire {"]
    names = [f"{space}::{n}" for n in request["structs"]]
    for name, fields in zip(names, request["structs"].values(), strict=True):
        read = " ".join(f"nl_wire::read(in, v.{f});" for f, _ in fields)
        write = " out += ','; ".join(f"nl_wire::write(out, v.{f});" for f, _ in fields)
        out += [f"template <> struct Struct<{name}> {{", f"    static void read(In& in, {name}& v);", f"    static void write(Out& out, const {name}& v);", "};"]
        out += [f"inline void Struct<{name}>::read(In& in, {name}& v) {{ in.take('['); {read} in.take(']'); }}"]
        out += [f"inline void Struct<{name}>::write(Out& out, const {name}& v) {{ out += '['; {write} out += ']'; }}"]
    return "\n".join([*out, "}", f"NL_EXPORT({space}::{request['target']})", ""])


class Slot:
    def __init__(self, request: dict[str, Any]) -> None:
        self.folder = folder = Path(request["dir"])
        (folder / "unit.cpp").write_text(unit(request))
        builds = [(name, subprocess.Popen([*COMMON, *flags, "unit.cpp", "-o", f"{name}.so"], cwd=folder, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)) for name, flags in (("checked", CHECKED), ("fast", FAST))]  # noqa: S603  # fmt: skip
        for name, build in builds:
            _, errors = build.communicate(timeout=120)
            if build.returncode:
                first = next((line for line in errors.splitlines() if "error:" in line), errors[-300:])
                raise RuntimeError(f"it doesn't compile: {first}")
            library = ctypes.CDLL(str(folder / f"{name}.so"))
            library.nl_call.restype = ctypes.c_char_p
            library.nl_run.restype = ctypes.c_longlong
            setattr(self, name, library)

    def call(self, wire: list[Any]) -> dict[str, Any]:
        text = json.dumps(wire, ensure_ascii=False).encode()
        checked = json.loads(self.checked.nl_call(text))  # type: ignore[attr-defined]
        if checked == {"err": "ub"} or "crash" in checked:
            return checked
        fast = json.loads(self.fast.nl_call(text))  # type: ignore[attr-defined]
        if fast != checked:
            return {"crash": f"the fast build gives {str(fast)[:200]} and the checked build {str(checked)[:200]}"}
        return fast


def ask(name: str, wire: list[Any], library: Any) -> dict[str, Any]:
    """The answers that the proofs treat as unknown, from the same C library that the code uses."""
    if name == "sorted":
        xs = (ctypes.c_double * len(wire[0]))(*[hex_float(v) for v in wire[0]])
        library.nl_sort(xs, ctypes.c_long(len(xs)))
        return {"ok": [float_hex(x) for x in xs]}
    values = [math.nan if v == "nan" else hex_float(v) for v in wire]
    if name == "cpp:":
        if math.isfinite(values[0]):
            return {"ok": f"{values[0]:.6f}"}
        return {"ok": ("-" if math.copysign(1, values[0]) < 0 else "") + ("nan" if values[0] != values[0] else "inf")}
    if name.startswith("cpp:"):
        low, high = {"i32": (-(2**31), 2**31), "i64": (-(2**63), 2**63), "u32": (0, 2**32), "u64": (0, 2**64)}[name[4:]]
        if not math.isfinite(values[0]) or not low <= math.trunc(values[0]) < high:
            return {"err": "ub"}
        return {"ok": math.trunc(values[0])}
    function = getattr(ctypes.CDLL("libm.so.6"), name.removeprefix("std::"))
    function.restype, function.argtypes = ctypes.c_double, [ctypes.c_double] * len(values)
    answer = function(*values)
    return {"ok": "nan" if answer != answer else float_hex(answer)}


def bench(old: Any, new: Any, cases: list[list[Any]], rounds: int, floor_ms: float, fine: int = 1) -> list[list[int]]:
    """Time both versions in turn. Each round gives [old, new] in nanoseconds for the same work."""
    libraries = [old.fast, new.fast]
    text = json.dumps(cases, ensure_ascii=False).encode()
    for library in libraries:
        library.nl_prepare(text)
        library.nl_run(1)
    slowest = max(1, *(library.nl_run(1) for library in libraries))
    repeat = int(floor_ms * 1e6 / slowest) + 1
    samples = []
    for number in range(rounds):
        taken = [0, 0]
        for index in (0, 1) if number % 2 == 0 else (1, 0):
            taken[index] = libraries[index].nl_run(repeat) * fine // repeat
        samples.append(taken)
    return samples


def memory(old: Slot, new: Slot, cases: list[Any]) -> dict[str, Any]:
    """The peak of what `new` hands out in one call. A fresh process does it, so that the counter is there before the C++ library."""
    folder = old.folder
    counter = folder / "counter.so"
    subprocess.run(["clang++", "-std=c++20", "-O2", "-shared", "-fPIC", str(HERE / "counter.cpp"), "-o", str(counter)], check=True, capture_output=True, timeout=120)  # noqa: S603, S607
    command = [sys.executable, str(Path(__file__).resolve()), "--count", str(counter), str(old.folder / "fast.so"), str(new.folder / "fast.so")]
    run = subprocess.run(command, input=json.dumps(cases, ensure_ascii=False), capture_output=True, text=True, timeout=300, check=True)  # noqa: S603
    return json.loads(run.stdout)


def count(counter: str, *files: str) -> None:
    counting = ctypes.CDLL(counter, mode=ctypes.RTLD_GLOBAL)
    counting.nl_count_used.restype = counting.nl_count_peak.restype = ctypes.c_longlong
    libraries = [ctypes.CDLL(f) for f in files]
    peaks = []
    for case, _ in json.loads(sys.stdin.read()):
        row = []
        for library in libraries:
            library.nl_run.restype = ctypes.c_longlong
            library.nl_prepare(json.dumps([case], ensure_ascii=False).encode())
            library.nl_run(1)
            before = counting.nl_count_used()
            counting.nl_count_start()
            library.nl_run(1)
            row.append(counting.nl_count_peak() - before)
        peaks.append(row)
    print(json.dumps({"peaks": peaks}))


def main() -> None:
    slots: dict[str, Slot] = {}
    out = sys.stdout
    sys.stdout = sys.stderr
    for line in sys.stdin:
        request = json.loads(line)
        try:
            kind = request["op"]
            answer: Any = True
            if kind == "load":
                slots[request["slot"]] = Slot(request)
            elif kind == "calls":
                answer = [slots[request["slot"]].call(c) for c in request["cases"]]
            elif kind == "ask":
                answer = ask(request["name"], request["args"], next(iter(slots.values())).fast)  # type: ignore[attr-defined]
            elif kind == "bench":
                answer = bench(slots["old"], slots["new"], request["cases"], request["rounds"], request["floor_ms"], request.get("fine", 1))
            elif kind == "memory":
                answer = memory(slots["old"], slots["new"], request["cases"])
            reply = {"answer": answer}
        except Exception as error:
            reply = {"error": f"{type(error).__name__}: {error}"[:600]}
        out.write(json.dumps(reply) + "\n")
        out.flush()


if __name__ == "__main__":
    count(*sys.argv[2:]) if sys.argv[1:2] == ["--count"] else main()
