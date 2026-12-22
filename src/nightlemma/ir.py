"""The shared form every language is translated into, before it becomes Lean.

Types are strings ("int", "float", "bool", "str", the fixed-size "i32", "i64", "u32", "u64", and "ZZ", which stands for one fixed object:
SymPy's ring of integers) or lists: ["opt", T], ["list", T], ["tuple", T, ...], ["dict", K, V], ["rec", name]. ["seq", T] is a Python tuple
of any length. "u8" is one byte: Python's `bytes` is ["seq", "u8"] and `bytearray` is ["list", "u8"].

Expressions and statements are plain dicts, so an adapter in any language can produce them as JSON.
Every expression carries its type under "t".

Expression kinds ("k"):
  lit(v)  var(n)  none  some(e)  field(e, f)  rec(r, fs)  upd(e, f, v)
  tup(es)  proj(e, i)  list(es)  op(op, as)  ext(n, as)  call(n, as)
  if(c, a, b)  match(e, v, some, none)  let(n, e, b)
  conv(e): between integer types  fail(kind): always fails, kind "other:Name" for an exception of that name  idx(e, i, kind)  idxmodify(e, i, x, body, kind)
  map(x, src, body)  filter(x, src, body)  flat(x, src, body)  any(x, src, body)  all(x, src, body)
Statement kinds ("s"):
  let(n, e)  if(c, a, b)  match(e, v, a, b)  for(x, src, body)  while(body): until a break or a return  ret(e)  cont  break
"""

from __future__ import annotations

import struct
from typing import Any

Type = Any
Expr = dict[str, Any]
Stmt = dict[str, Any]


class Unsupported(Exception):
    """The function uses something outside the supported subset. The message says what to change."""


def float_bits(value: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", value))[0]


def bits_float(bits: int) -> float:
    return struct.unpack("<d", struct.pack("<Q", bits))[0]


# name -> (argument types, result type, can it fail?). "T", "K" and "V" are type variables.
OPS: dict[str, tuple[list[Type], Type, bool]] = {
    "iadd": (["int", "int"], "int", False),
    "isub": (["int", "int"], "int", False),
    "imul": (["int", "int"], "int", False),
    "ineg": (["int"], "int", False),
    "iabs": (["int"], "int", False),
    "imax": (["int", "int"], "int", False),
    "imin": (["int", "int"], "int", False),
    "ifloordiv": (["int", "int"], "int", True),
    "imod": (["int", "int"], "int", True),
    "itruediv": (["int", "int"], "float", True),
    "ieq": (["int", "int"], "bool", False),
    "ilt": (["int", "int"], "bool", False),
    "ile": (["int", "int"], "bool", False),
    "ofint": (["int"], "float", False),
    "fadd": (["float", "float"], "float", False),
    "fsub": (["float", "float"], "float", False),
    "fmul": (["float", "float"], "float", False),
    "fdiv": (["float", "float"], "float", False),
    "pydiv": (["float", "float"], "float", True),
    "fneg": (["float"], "float", False),
    "fabs": (["float"], "float", False),
    "pyfmax": (["float", "float"], "float", False),
    "pyfmin": (["float", "float"], "float", False),
    "feq": (["float", "float"], "bool", False),
    "flt": (["float", "float"], "bool", False),
    "fle": (["float", "float"], "bool", False),
    "fround": (["float", "int"], "float", False),
    "fsum": ([["list", "float"]], "float", False),
    "fsorted": ([["list", "float"]], ["list", "float"], False),
    "isum": ([["list", "int"]], "int", False),
    "maxints": ([["list", "int"]], "int", True),
    "minints": ([["list", "int"]], "int", True),
    "seq": (["str", "str"], "bool", False),
    "beq": (["bool", "bool"], "bool", False),
    "concat": (["str", "str"], "str", False),
    "intstr": (["int"], "str", False),
    "join": (["str", ["list", "str"]], "str", False),
    "sortedstr": ([["list", "str"]], ["list", "str"], False),
    "and": (["bool", "bool"], "bool", False),
    "or": (["bool", "bool"], "bool", False),
    "not": (["bool"], "bool", False),
    "len": ([["list", "T"]], "int", False),
    "append": ([["list", "T"], ["list", "T"]], ["list", "T"], False),
    "reverse": ([["list", "T"]], ["list", "T"], False),
    "pyget": ([["list", "T"], "int"], "T", True),
    "jsget": ([["list", "T"], "int"], "T", True),
    "slice": ([["list", "T"], ["opt", "int"], ["opt", "int"]], ["list", "T"], False),
    "range": (["int", "int"], ["list", "int"], False),
    "rangestep": (["int", "int", "int"], ["list", "int"], True),
    "enum": ([["list", "T"]], ["list", ["tuple", "int", "T"]], False),
    "zip": ([["list", "T"], ["list", "V"]], ["list", ["tuple", "T", "V"]], False),
    "dictget?": ([["dict", "K", "V"], "K"], ["opt", "V"], False),
    "dictget": ([["dict", "K", "V"], "K"], "V", True),
    "dicthas": ([["dict", "K", "V"], "K"], "bool", False),
    "dictset": ([["dict", "K", "V"], "K", "V"], ["dict", "K", "V"], False),
    "dictsetdefault": ([["dict", "K", "V"], "K", "V"], ["dict", "K", "V"], False),
    "dictitems": ([["dict", "K", "V"]], ["list", ["tuple", "K", "V"]], False),
    "dictkeys": ([["dict", "K", "V"]], ["list", "K"], False),
    "dictvalues": ([["dict", "K", "V"]], ["list", "V"], False),
    "dictlen": ([["dict", "K", "V"]], "int", False),
    # Fixed-size integers. "m" wraps around, "c" is signed C++, where overflow is undefined, "j" is Java.
    **{name: (["T", "T"], "T", False) for name in ("madd", "msub", "mmul", "mand", "mor", "mxor", "mmax", "mmin", "mshl", "mshr", "mushr")},
    **{name: (["T"], "T", False) for name in ("mneg", "mnot")},
    **{name: (["T", "T"], "T", True) for name in ("cadd", "csub", "cmul", "cdiv", "crem", "jdiv", "jrem")},
    "cneg": (["T"], "T", True),
    "cshl": (["T", "int"], "T", True),
    "cshr": (["T", "int"], "T", True),
    "meq": (["T", "T"], "bool", False),
    "mlt": (["T", "T"], "bool", False),
    "mle": (["T", "T"], "bool", False),
    "mrange": (["T", "T"], ["list", "T"], False),
    "mrangedown": (["T", "T"], ["list", "T"], False),
    "msorted": ([["list", "T"]], ["list", "T"], False),
    "csortf": ([["list", "float"]], ["list", "float"], True),
    "filled": (["int", "T"], ["list", "T"], True),
    # Python lists and tuples of any length.
    "repeat": (["T", "int"], ["list", "T"], False),
    "repeats": ([["list", "T"], "int"], ["list", "T"], False),
    "geq": (["T", "T"], "bool", False),
    "listhas": ([["list", "T"], "T"], "bool", False),
    "sortedints": ([["list", "int"]], ["list", "int"], False),
    "toseq": ([["list", "T"]], ["seq", "T"], False),
    "unseq": ([["seq", "T"]], ["list", "T"], False),
    "poplast": ([["list", "T"]], ["tuple", ["list", "T"], "T"], True),
    "strlen": (["str"], "int", False),
    "ipow": (["int", "int"], "int", False),
    "ishr": (["int", "int"], "int", False),
    "ipowv": (["int", "int"], "int", True),
    "ishlv": (["int", "int"], "int", True),
    "ishrv": (["int", "int"], "int", True),
    "popfirst": ([["list", "T"]], ["tuple", ["list", "T"], "T"], True),
    "insert": ([["list", "T"], "int", "T"], ["list", "T"], False),
    "imodlit": (["int", "int"], "int", False),
    # Bits of Python's whole numbers, which have no fixed size, and raw bytes.
    "iand": (["int", "int"], "int", False),
    "ior": (["int", "int"], "int", False),
    "ixor": (["int", "int"], "int", False),
    "tobyte": (["int"], "u8", True),
    "translate": ([["list", "u8"], ["list", "u8"]], ["list", "u8"], True),
    "slicestep": ([["list", "T"], ["opt", "int"], ["opt", "int"], "int"], ["list", "T"], False),
    "sliceset": ([["list", "T"], ["opt", "int"], ["opt", "int"], ["list", "T"]], ["list", "T"], False),
    "setstep": ([["list", "T"], ["opt", "int"], ["opt", "int"], "int", ["list", "T"]], ["list", "T"], True),
    "setstepbytes": ([["list", "u8"], ["opt", "int"], ["opt", "int"], "int", ["list", "u8"]], ["list", "u8"], True),
    "setanystepbytes": ([["list", "u8"], ["opt", "int"], ["opt", "int"], "int", ["list", "u8"]], ["list", "u8"], True),
}
# Fixed-size integer types: (bits, signed).
MACHINE = {"i32": (32, True), "i64": (64, True), "u32": (32, False), "u64": (64, False), "u8": (8, False)}
# These take a function as last argument: {"k": "modify", ...} is handled on its own.


def lit(value: Any) -> Expr:
    if value is None:
        raise ValueError("use none(type)")
    if isinstance(value, bool):
        return {"k": "lit", "t": "bool", "v": value}
    if isinstance(value, int):
        return {"k": "lit", "t": "int", "v": value}
    if isinstance(value, float):
        return {"k": "lit", "t": "float", "v": float_bits(value)}
    return {"k": "lit", "t": "str", "v": value}


def var(name: str, type_: Type) -> Expr:
    return {"k": "var", "n": name, "t": type_}


def none(type_: Type) -> Expr:
    return {"k": "none", "t": ["opt", type_]}


def _match(pattern: Type, actual: Type, bound: dict[str, Type]) -> bool:
    if isinstance(pattern, str):
        if pattern in ("T", "K", "V"):
            if pattern in bound:
                return bound[pattern] == actual
            bound[pattern] = actual
            return True
        return pattern == actual
    return (
        isinstance(actual, list)
        and len(actual) == len(pattern)
        and all(_match(p, a, bound) if i else p == a for i, (p, a) in enumerate(zip(pattern, actual, strict=True)))
    )


def _fill(pattern: Type, bound: dict[str, Type]) -> Type:
    if isinstance(pattern, str):
        return bound.get(pattern, pattern)
    return [pattern[0], *(_fill(p, bound) for p in pattern[1:])]


def op(name: str, *args: Expr) -> Expr:
    params, result, _ = OPS[name]
    bound: dict[str, Type] = {}
    if len(args) != len(params) or not all(
        _match(p, a["t"], bound) for p, a in zip(params, args, strict=True)
    ):
        raise Unsupported(f"{name} got {[show_type(a['t']) for a in args]}")
    return {"k": "op", "op": name, "as": list(args), "t": _fill(result, bound)}


def comparable(type_: Type) -> bool:
    """Whether Lean can decide if two values are equal, and Python's == means the same. Floats are left out because of NaN."""
    if isinstance(type_, str):
        return type_ in ("int", "bool", "str", *MACHINE)
    return type_[0] in ("opt", "list", "seq", "tuple") and all(comparable(t) for t in type_[1:])


def show_type(type_: Type) -> str:
    if isinstance(type_, str):
        return type_
    if type_[0] == "rec":
        return type_[1]
    return f"{type_[0]}[{', '.join(show_type(t) for t in type_[1:])}]"


def children(node: Any) -> list[Any]:
    """Every direct child expression or statement of a node."""
    found = []
    if isinstance(node, dict):
        for key, value in node.items():
            if key in ("t", "n", "f", "r", "x", "v") and not isinstance(value, dict):
                continue
            if isinstance(value, dict):
                found += list(value.values()) if key == "fs" else [value]
            elif isinstance(value, list):
                found += [item for item in value if isinstance(item, dict)]
    return found


def walk(node: Any):
    yield node
    for child in children(node):
        yield from walk(child)


def walk_body(body: list[Stmt]):
    for statement in body:
        yield from walk(statement)


def partial_functions(module: dict[str, Any]) -> set[str]:
    """Names of the functions in a module that can fail."""
    failing: set[str] = set()
    for function in module["fns"]:
        if any(is_partial(node, module, failing) or (node.get("k") == "call" and node["n"] == function["name"]) for node in walk_body(function["body"])):
            failing.add(function["name"])
    return failing


def is_partial(node: Any, module: dict[str, Any], failing: set[str]) -> bool:
    """Whether this node on its own, children aside, can fail."""
    kind = node.get("k")
    if kind == "op":
        return OPS[node["op"]][2]
    if kind == "ext":
        return module["externs"][node["n"]]["raises"]
    if kind == "call":
        return node["n"] in failing
    return kind in ("modify", "dictmodify", "toint", "fnr", "fail", "idx", "idxmodify")


def limits(type_: str) -> tuple[int, int]:
    """The smallest and largest value of a fixed-size integer type."""
    bits, signed = MACHINE[type_]
    return (-(1 << bits - 1), (1 << bits - 1) - 1) if signed else (0, (1 << bits) - 1)


def wrap(value: int, type_: str) -> int:
    low, high = limits(type_)
    return (value - low) % (high - low + 1) + low
