"""How values travel between this program and the workers.

Both ends know every type, so the wire form is compact and exact: floats travel as the 16 hex
digits of their bits, optional values as null or a one-element list, records as lists of fields.
Anything that does not match its type is written as {"odd": ...}, so it can never compare equal by
accident.
"""

from __future__ import annotations

import struct
from typing import Any

from .ir import Type

Structs = dict[str, list[list[Any]]]


def float_hex(value: float) -> str:
    return struct.pack(">d", value).hex()


def hex_float(text: str) -> float:
    return struct.unpack(">d", bytes.fromhex(text))[0]


OCTETS = (["seq", "u8"], ["list", "u8"])  # bytes and bytearray travel as hex digits


def encode(value: Any, t: Type, structs: Structs, strict: bool = False) -> Any:
    """`strict` is for real Python results, where a tuple is not a list."""
    if t == "ZZ":
        return 0
    if t == "float":
        if isinstance(value, float):
            return "nan" if value != value else float_hex(value)
        return {"odd": repr(value)}
    if isinstance(t, str):
        wanted = {"bool": bool, "str": str}.get(t, int)
        return value if type(value) is wanted else {"odd": repr(value)}
    if t in OCTETS:
        if strict and type(value) is not (bytes if t[0] == "seq" else bytearray):
            return {"odd": repr(value)[:200]}
        return bytes(value).hex()
    if t[0] == "opt":
        return None if value is None else [encode(value, t[1], structs, strict)]
    if t[0] in ("list", "seq"):
        if strict and type(value) is not (list if t[0] == "list" else tuple):
            return {"odd": repr(value)[:200]}
        return [encode(v, t[1], structs, strict) for v in value]
    if t[0] == "tuple":
        if (strict and type(value) is not tuple) or len(value) != len(t) - 1:
            return {"odd": repr(value)}
        return [encode(v, part, structs, strict) for v, part in zip(value, t[1:], strict=True)]
    if t[0] == "dict":
        pairs = value.items() if isinstance(value, dict) else value
        return [[encode(k, t[1], structs, strict), encode(v, t[2], structs, strict)] for k, v in pairs]
    if isinstance(value, dict):
        fields = structs[t[1]]
        if set(value) != {f for f, _ in fields}:
            return {"odd": sorted(value)}
        return [encode(value[f], ft, structs, strict) for f, ft in fields]
    return [encode(getattr(value, f), ft, structs, strict) for f, ft in structs[t[1]]]


def decode(value: Any, t: Type, structs: Structs, build: Any = None) -> Any:
    """The plain form, or real objects when `build(record name, fields)` is given."""
    if isinstance(value, dict):
        raise TypeError(f"a {t} came back as {value['odd']}")
    if t == "ZZ":
        return build("ZZ", {}) if build else 0
    if t == "float":
        return float("nan") if value == "nan" else hex_float(value)
    if isinstance(t, str):
        return value
    if t in OCTETS:
        data = bytes.fromhex(value)
        if build:
            return data if t[0] == "seq" else bytearray(data)
        return tuple(data) if t[0] == "seq" else list(data)
    if t[0] == "opt":
        return None if value in (None, 0) else decode(value[0], t[1], structs, build)
    if t[0] in ("list", "seq"):
        items = [decode(v, t[1], structs, build) for v in value]
        return tuple(items) if t[0] == "seq" else items
    if t[0] == "tuple":
        return tuple(decode(v, part, structs, build) for v, part in zip(value, t[1:], strict=True))
    if t[0] == "dict":
        pairs = [(decode(k, t[1], structs, build), decode(v, t[2], structs, build)) for k, v in value]
        return dict(pairs) if build else pairs
    fields = {f: decode(v, ft, structs, build) for (f, ft), v in zip(structs[t[1]], value, strict=True)}
    return build(t[1], fields) if build else fields
