"""One plain form for values, so Python, Node and Lean results can be compared bit by bit.

Records become dicts of their fields, dictionaries become lists of pairs, None stays None, and
floats keep their exact bits. A failure is `Failed(kind)`.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

from .ir import MACHINE, Type, bits_float, float_bits, limits
from .lean import ident, lean_string, lean_type


@dataclass(frozen=True)
class Failed:
    kind: str


def error_kind(error: BaseException) -> str:
    """The Lean name for a Python error, or a re-raise when it is not one the model knows."""
    for types, kind in (
        ((ZeroDivisionError,), "zeroDiv"),
        ((KeyError,), "key"),
        ((IndexError,), "index"),
        ((ValueError, OverflowError), "value"),
    ):
        if isinstance(error, types):
            return kind
    raise error


def plain(value: Any, t: Type, structs: dict[str, list[list[Any]]]) -> Any:
    """A real Python value (or parsed JSON from Node) in the plain form."""
    if isinstance(value, Failed):
        return value
    if t == "float":
        return float(value)
    if t == "ZZ":
        return 0
    if isinstance(t, str):
        expected = {"bool": bool, "str": str}.get(t, int)
        if not isinstance(value, expected) or (expected is int and isinstance(value, bool)):
            raise TypeError(f"expected {t}, got {value!r}")
        if t in MACHINE and not limits(t)[0] <= value <= limits(t)[1]:
            raise TypeError(f"expected {t}, got {value!r}")
        return value
    if t[0] == "opt":
        return None if value is None else plain(value, t[1], structs)
    if t[0] in ("list", "seq"):
        items = [plain(v, t[1], structs) for v in value]
        return tuple(items) if t[0] == "seq" else items
    if t[0] == "tuple":
        return tuple(plain(v, part, structs) for v, part in zip(value, t[1:], strict=True))
    if t[0] == "dict":
        pairs = value.items() if isinstance(value, dict) else value
        return [(plain(k, t[1], structs), plain(v, t[2], structs)) for k, v in pairs]
    get = value.get if isinstance(value, dict) else lambda f: getattr(value, f)
    return {f: plain(get(f), ft, structs) for f, ft in structs[t[1]]}


def ser(value: Any, t: Type, structs: dict[str, list[list[Any]]]) -> str:
    """The same text `NL.Ser` gives in Lean."""
    if isinstance(value, Failed):
        return f"E:{value.kind}"
    if t == "float":
        return "f:nan" if math.isnan(value) else f"f:{float_bits(value)}"
    if t == "int" or (isinstance(t, str) and t in MACHINE):
        return f"i:{value}"
    if t == "ZZ":
        return "u"
    if t == "bool":
        return "b:1" if value else "b:0"
    if t == "str":
        return f"s:{len(value.encode())}:{value}"
    if t[0] == "opt":
        return "N" if value is None else "S" + ser(value, t[1], structs)
    if t[0] in ("list", "seq"):
        return "[" + ",".join(ser(v, t[1], structs) for v in value) + "]"
    if t[0] == "tuple":
        parts = [ser(v, part, structs) for v, part in zip(value, t[1:], strict=True)]
        text = parts[-1]
        for part in reversed(parts[:-1]):
            text = f"({part},{text})"
        return text
    if t[0] == "dict":
        return "[" + ",".join(f"({ser(k, t[1], structs)},{ser(v, t[2], structs)})" for k, v in value) + "]"
    return "{" + ",".join(ser(value[f], ft, structs) for f, ft in structs[t[1]]) + "}"


def lean_value(value: Any, t: Type, structs: dict[str, list[list[Any]]]) -> str:
    """A Lean term for a value, with floats as `Float`."""
    if t == "float":
        return f"(Float.ofBits {float_bits(value)})"
    if t == "int" or (isinstance(t, str) and t in MACHINE):
        return f"({value} : {lean_type(t)})"
    if t == "ZZ":
        return "()"
    if t == "bool":
        return "true" if value else "false"
    if t == "str":
        return lean_string(value)
    if t[0] == "opt":
        return "none" if value is None else f"(some {lean_value(value, t[1], structs)})"
    if t[0] in ("list", "seq"):
        return "[" + ", ".join(lean_value(v, t[1], structs) for v in value) + "]"
    if t[0] == "tuple":
        return "(" + ", ".join(lean_value(v, part, structs) for v, part in zip(value, t[1:], strict=True)) + ")"
    if t[0] == "dict":
        return "[" + ", ".join(f"({lean_value(k, t[1], structs)}, {lean_value(v, t[2], structs)})" for k, v in value) + "]"
    fields = ", ".join(f"{ident(f)} := {lean_value(value[f], ft, structs)}" for f, ft in structs[t[1]])
    return f"({{ {fields} }} : Prog.{ident(t[1])} Float)"


def concrete_type(t: Type) -> str:
    """The Lean type of a value in a test run."""
    text = lean_type(t)
    return _swap(text)


def _swap(text: str) -> str:
    import re

    text = re.sub(r"\((\w+) F\)", r"(Prog.\1 Float)", text)
    return re.sub(r"(?<![\w.])F(?!\w)", "Float", text)


__all__ = ["Failed", "bits_float", "concrete_type", "error_kind", "lean_value", "plain", "ser"]
