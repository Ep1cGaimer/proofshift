"""A pytest plugin that notes which types a repo's own tests pass to its module-level functions, and keeps some real inputs.

Set WATCH_ROOT to the package folder and WATCH_OUT to a folder. Each process writes one file.
Only plain values are kept: int, bool, float, str, None, lists, tuples and dictionaries of those, and SymPy's ring of integers.
"""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path
from typing import Any

ROOT = str(Path(os.environ["WATCH_ROOT"]).resolve()) + os.sep
OUT = Path(os.environ["WATCH_OUT"])
SKIP = ("/tests/", "/testing/", "/benchmarks/", "/_vendor/")
MON = sys.monitoring
TOOL = MON.PROFILER_ID
KEEP = 80
BIG = 4000
PLAIN = {"NumberObject"}  # classes of whole numbers that count as int, because they leave the arithmetic as it is

seen: dict[tuple[str, str, int], dict[str, Any]] = {}
wanted: dict[Any, dict[str, Any] | None] = {}


def shape(value: Any, room: int = 400) -> str:
    """A type as text. "?" means a value that isn't plain."""
    kind = type(value)
    if kind in (int, bool, float, str):
        return kind.__name__
    if value is None:
        return "None"
    if kind in (bytes, bytearray):
        return kind.__name__
    if issubclass(kind, int) and kind.__name__ in PLAIN:
        return "int"
    if kind in (list, tuple):
        parts = [shape(v, 60) for v in value[:room]]
        if "?" in "".join(parts):
            return "?"
        if kind is tuple:
            return f"tuple[{', '.join(parts)}]"
        return f"list[{' | '.join(sorted(set(parts)))}]"
    if kind is dict:
        pairs = list(value.items())[:room]
        keys, values = {shape(k, 60) for k, _ in pairs}, {shape(v, 60) for _, v in pairs}
        if "?" in "".join(keys | values):
            return "?"
        return f"dict[{' | '.join(sorted(keys))}, {' | '.join(sorted(values))}]"
    if kind.__name__ in ("IntegerRing", "PythonIntegerRing"):
        return "ZZ"
    return "?"


def freeze(value: Any) -> Any:
    kind = type(value)
    if kind in (bytes, bytearray):
        return {"b": bytes(value).hex()}
    if issubclass(kind, int) and kind.__name__ in PLAIN:
        return int(value)
    if kind is float:
        return {"f": value.hex()}
    if kind is list:
        return [freeze(v) for v in value]
    if kind is tuple:
        return {"t": [freeze(v) for v in value]}
    if kind is dict:
        return {"d": [[freeze(k), freeze(v)] for k, v in value.items()]}
    if kind.__name__ in ("IntegerRing", "PythonIntegerRing"):
        return {"z": 0}
    return value


def size(value: Any) -> int:
    if isinstance(value, (list, tuple)):
        return 1 + sum(size(v) for v in value[:2000])
    if isinstance(value, dict):
        return 1 + sum(size(k) + size(v) for k, v in value.items())
    return 1 + (len(value) // 8 if isinstance(value, (str, bytes, bytearray)) else 0)


def on_start(code: Any, offset: int) -> Any:
    file = code.co_filename
    if not file.startswith(ROOT) or any(s in file for s in SKIP) or code.co_qualname != code.co_name or code.co_name.startswith("<") or code.co_flags & 0x2AC:
        return MON.DISABLE
    frame = sys._getframe(1)
    names = code.co_varnames[: code.co_argcount + code.co_kwonlyargcount]
    values = [frame.f_locals[n] for n in names]
    key = (file[len(ROOT) :], code.co_name, code.co_firstlineno)
    entry = seen.setdefault(key, {"names": names, "calls": 0, "shapes": {}, "returns": [], "samples": {}, "outer": set()})
    entry["calls"] += 1
    outer = tuple(map(type, values))
    if entry["calls"] > 2000 and outer in entry["outer"] and entry["calls"] % 32:
        return None  # a busy function: from here on every 32nd call, and every call with new outer types
    entry["outer"].add(outer)
    shapes = [shape(v) for v in values]
    text = json.dumps(shapes)
    entry["shapes"][text] = entry["shapes"].get(text, 0) + 1
    if "?" in shapes and len(entry["shapes"]) > 40:
        return None
    if "?" not in shapes and len(entry["samples"]) < KEEP * 4:
        large = sum(size(v) for v in values)
        if large < BIG:
            frozen = json.dumps([freeze(v) for v in values])
            entry["samples"].setdefault(frozen, large)
    return None


def on_return(code: Any, offset: int, value: Any) -> Any:
    file = code.co_filename
    if not file.startswith(ROOT) or any(s in file for s in SKIP) or code.co_qualname != code.co_name or code.co_name.startswith("<"):
        return MON.DISABLE
    entry = seen.get((file[len(ROOT) :], code.co_name, code.co_firstlineno))
    if entry is not None and (entry["calls"] <= 2000 or entry["calls"] % 32 == 0):
        text = shape(value)
        if text not in entry["returns"]:
            entry["returns"].append(text)
    return None


def pytest_configure(config: Any) -> None:
    MON.use_tool_id(TOOL, "watch-types")
    MON.register_callback(TOOL, MON.events.PY_START, on_start)
    MON.register_callback(TOOL, MON.events.PY_RETURN, on_return)
    MON.set_events(TOOL, MON.events.PY_START | MON.events.PY_RETURN)


def pytest_unconfigure(config: Any) -> None:
    MON.set_events(TOOL, 0)
    rows = []
    for (file, name, line), entry in sorted(seen.items()):
        by_size = sorted(entry["samples"].items(), key=lambda p: p[1])
        step = max(1, len(by_size) / KEEP)
        chosen = [by_size[int(i * step)][0] for i in range(min(KEEP, len(by_size)))]
        rows.append({"file": file, "name": name, "line": line, "names": entry["names"], "calls": entry["calls"], "shapes": entry["shapes"], "returns": entry["returns"], "samples": chosen})
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / f"types-{os.getpid()}.json").write_text(json.dumps(rows))
