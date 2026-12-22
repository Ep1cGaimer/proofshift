"""Runs the shared form directly, with Python's own numbers.

This is the middle link of the translation test: the real function, this interpreter and the
Lean definitions must all agree. Calls the proofs treat as unknown are sent to an oracle, which
asks the real language, and are recorded so that Lean can replay them.
"""

from __future__ import annotations

import contextlib
import itertools
from typing import Any

from .ir import MACHINE, Expr, Stmt, bits_float, limits, wrap
from .values import Failed, ser

FLOAT = "float"


class Stop(Exception):
    """The program failed in a way the model knows about."""

    def __init__(self, kind: str) -> None:
        super().__init__(kind)
        self.kind = kind


class Return(Exception):
    def __init__(self, value: Any) -> None:
        super().__init__()
        self.value = value


class Continue(Exception):
    pass


class Break(Exception):
    pass


class Interpreter:
    def __init__(self, module: dict[str, Any], oracle: Any) -> None:
        self.module = module
        self.structs = module["structs"]
        self.oracle = oracle
        self.fns = {f["name"]: f for f in module["fns"]}
        # table name -> {call text: (answer, type)}
        self.tables: dict[str, dict[str, Any]] = {n: {} for n in ("fs", "is", "ss", "ls", "fr")}
        self.externs: dict[str, dict[str, Any]] = {}

    def run(self, args: list[Any]) -> Any:
        try:
            return self.call(self.module["target"], args)
        except Stop as stop:
            return Failed(stop.kind)

    def call(self, name: str, args: list[Any]) -> Any:
        fn = self.fns[name]
        scope = {n: a for (n, _), a in zip(fn["params"], args, strict=True)}
        try:
            self.block(fn["body"], scope)
        except Return as result:
            return result.value
        raise AssertionError("a function ended without return")

    def block(self, body: list[Stmt], scope: dict[str, Any]) -> None:
        for s in body:
            kind = s["s"]
            if kind == "let":
                scope[s["n"]] = self.ev(s["e"], scope)
            elif kind == "if":
                self.block(s["a"] if self.ev(s["c"], scope) else s["b"], scope)
            elif kind == "match":
                value = self.ev(s["e"], scope)
                if value is None:
                    self.block(s["b"], scope)
                else:
                    scope[s["v"]] = value
                    self.block(s["a"], scope)
            elif kind == "for":
                try:
                    for item in list(self.ev(s["src"], scope)):
                        scope[s["x"]] = item
                        try:
                            self.block(s["body"], scope)
                        except Continue:
                            continue
                except Break:
                    pass
            elif kind == "while":
                try:
                    for passes in itertools.count():
                        if passes > 1_000_000:
                            raise Stop("diverge")
                        with contextlib.suppress(Continue):
                            self.block(s["body"], scope)
                except Break:
                    pass
            elif kind == "ret":
                raise Return(self.ev(s["e"], scope))
            elif kind == "cont":
                raise Continue
            else:
                raise Break

    def ev(self, e: Expr, scope: dict[str, Any]) -> Any:
        return getattr(self, f"k_{e['k']}")(e, scope)

    def ask(self, table: str, name: str, values: list[Any], types: list[Any], kind: str) -> Any:
        """Ask the real language, and record the question and the answer."""
        key = name + ("[" + ",".join(ser(v, t, self.structs) for v, t in zip(values, types, strict=True)) + "]" if kind == "named" else "".join(ser(v, t, self.structs) for v, t in zip(values, types, strict=True)))
        answer = self.oracle(name, values)
        self.tables[table][key] = answer
        if isinstance(answer, Failed):
            raise Stop(answer.kind)
        return answer

    def k_lit(self, e: Expr, scope: dict[str, Any]) -> Any:
        return bits_float(e["v"]) if e["t"] == FLOAT else e["v"]

    def k_none(self, e: Expr, scope: dict[str, Any]) -> Any:
        return None

    def k_some(self, e: Expr, scope: dict[str, Any]) -> Any:
        return self.ev(e["e"], scope)

    def k_var(self, e: Expr, scope: dict[str, Any]) -> Any:
        return scope[e["n"]]

    def k_field(self, e: Expr, scope: dict[str, Any]) -> Any:
        return self.ev(e["e"], scope)[e["f"]]

    def k_rec(self, e: Expr, scope: dict[str, Any]) -> Any:
        return {f: self.ev(v, scope) for f, v in e["fs"].items()}

    def k_upd(self, e: Expr, scope: dict[str, Any]) -> Any:
        base = self.ev(e["e"], scope)
        return {**base, e["f"]: self.ev(e["v"], scope)}

    def k_tup(self, e: Expr, scope: dict[str, Any]) -> Any:
        return tuple(self.ev(x, scope) for x in e["es"])

    def k_proj(self, e: Expr, scope: dict[str, Any]) -> Any:
        return self.ev(e["e"], scope)[e["i"]]

    def k_list(self, e: Expr, scope: dict[str, Any]) -> Any:
        return [self.ev(x, scope) for x in e["es"]]

    def k_if(self, e: Expr, scope: dict[str, Any]) -> Any:
        return self.ev(e["a"] if self.ev(e["c"], scope) else e["b"], scope)

    def k_match(self, e: Expr, scope: dict[str, Any]) -> Any:
        value = self.ev(e["e"], scope)
        return self.ev(e["none"], scope) if value is None else self.ev(e["some"], {**scope, e["v"]: value})

    def k_let(self, e: Expr, scope: dict[str, Any]) -> Any:
        return self.ev(e["b"], {**scope, e["n"]: self.ev(e["e"], scope)})

    def k_map(self, e: Expr, scope: dict[str, Any]) -> Any:
        return [self.ev(e["body"], {**scope, e["x"]: v}) for v in self.ev(e["src"], scope)]

    def k_filter(self, e: Expr, scope: dict[str, Any]) -> Any:
        return [v for v in self.ev(e["src"], scope) if self.ev(e["body"], {**scope, e["x"]: v})]

    def k_any(self, e: Expr, scope: dict[str, Any]) -> Any:
        return any(self.ev(e["body"], {**scope, e["x"]: v}) for v in self.ev(e["src"], scope))

    def k_all(self, e: Expr, scope: dict[str, Any]) -> Any:
        return all(self.ev(e["body"], {**scope, e["x"]: v}) for v in self.ev(e["src"], scope))

    def k_flat(self, e: Expr, scope: dict[str, Any]) -> Any:
        return [w for v in self.ev(e["src"], scope) for w in self.ev(e["body"], {**scope, e["x"]: v})]

    def k_todict(self, e: Expr, scope: dict[str, Any]) -> Any:
        return list(dict(self.ev(e["e"], scope)).items())

    def k_modify(self, e: Expr, scope: dict[str, Any]) -> Any:
        items = list(self.ev(e["e"], scope))
        i = self.ev(e["i"], scope)
        if not -len(items) <= i < len(items):
            raise Stop("index")
        items[i] = self.ev(e["body"], {**scope, e["x"]: items[i]})
        return items

    def k_dictmodify(self, e: Expr, scope: dict[str, Any]) -> Any:
        items = dict(self.ev(e["e"], scope))
        key = self.ev(e["i"], scope)
        if key not in items:
            raise Stop("key")
        items[key] = self.ev(e["body"], {**scope, e["x"]: items[key]})
        return list(items.items())

    def k_conv(self, e: Expr, scope: dict[str, Any]) -> Any:
        value = self.ev(e["e"], scope)
        return value if e["t"] == "int" else wrap(value, e["t"])

    def k_fail(self, e: Expr, scope: dict[str, Any]) -> Any:
        raise Stop(e["kind"])

    def k_idx(self, e: Expr, scope: dict[str, Any]) -> Any:
        xs = self.ev(e["e"], scope)
        i = self.ev(e["i"], scope)
        if not 0 <= i < len(xs):
            raise Stop(e["kind"])
        return xs[i]

    def k_idxmodify(self, e: Expr, scope: dict[str, Any]) -> Any:
        items = list(self.ev(e["e"], scope))
        i = self.ev(e["i"], scope)
        if not 0 <= i < len(items):
            raise Stop(e["kind"])
        items[i] = self.ev(e["body"], {**scope, e["x"]: items[i]})
        return items

    def k_ext(self, e: Expr, scope: dict[str, Any]) -> Any:
        values = [self.ev(a, scope) for a in e["as"]]
        key = "".join(ser(v, a["t"], self.structs) for v, a in zip(values, e["as"], strict=True))
        answer = self.oracle(e["n"], values)
        self.externs.setdefault(e["n"], {})[key] = answer
        if isinstance(answer, Failed):
            raise Stop(answer.kind)
        return answer

    def named(self, e: Expr, scope: dict[str, Any], table: str) -> Any:
        return self.ask(table, e["n"], [self.ev(a, scope) for a in e["as"]], [a["t"] for a in e["as"]], "named")

    def k_fn(self, e: Expr, scope: dict[str, Any]) -> Any:
        return self.named(e, scope, "fs")

    def k_jsfold(self, e: Expr, scope: dict[str, Any]) -> Any:
        smallest = e["n"] == "Math.min"
        result = float("inf") if smallest else float("-inf")
        for x in self.ev(e["e"], scope):
            result = _js_pick(result, x, smallest)
        return result

    def k_fnr(self, e: Expr, scope: dict[str, Any]) -> Any:
        return self.named(e, scope, "fr")

    def k_toint(self, e: Expr, scope: dict[str, Any]) -> Any:
        return self.named(e, scope, "is")

    def k_fmt(self, e: Expr, scope: dict[str, Any]) -> Any:
        return self.ask("ss", e["n"], [self.ev(e["as"][0], scope)], [FLOAT], "plain")

    def k_call(self, e: Expr, scope: dict[str, Any]) -> Any:
        return self.call(e["n"], [self.ev(a, scope) for a in e["as"]])

    def k_op(self, e: Expr, scope: dict[str, Any]) -> Any:
        name = e["op"]
        if name == "and":
            return self.ev(e["as"][0], scope) and self.ev(e["as"][1], scope)
        if name == "or":
            return self.ev(e["as"][0], scope) or self.ev(e["as"][1], scope)
        args = [self.ev(a, scope) for a in e["as"]]
        asked = {
            "itruediv": ("fs", "intDiv", ["int", "int"]),
            "fround": ("fs", "round", ["float", "int"]),
            "fsum": ("fs", "sum", [["list", "float"]]),
            "fsorted": ("ls", "sorted", [["list", "float"]]),
        }
        if name in ("itruediv", "pydiv", "ifloordiv", "imod") and args[1] == 0:
            raise Stop("zeroDiv")
        if name in asked:
            table, text, types = asked[name]
            return self.ask(table, text, args, types, "plain")
        if name in FIXED:
            return FIXED[name](e["as"][0]["t"], *args)
        if name == "csortf":
            if any(x != x for x in args[0]):
                raise Stop("ub")
            return self.ask("ls", "sorted", args, [["list", "float"]], "plain")
        return PURE[name](*args)


def _js_pick(a: float, b: float, smallest: bool) -> float:
    """Math.min or Math.max of two numbers, with JavaScript's rules for NaN and -0."""
    import math

    if a != a or b != b:
        return float("nan")
    if a == b:
        return min((a, b), key=lambda x: math.copysign(1, x)) if smallest else max((a, b), key=lambda x: math.copysign(1, x))
    return min(a, b) if smallest else max(a, b)


def _get(xs: list[Any], i: int, kind: str) -> Any:
    if not (-len(xs) if kind == "index" else 0) <= i < len(xs):
        raise Stop(kind)
    return xs[i]


def _set(d: list[Any], k: Any, v: Any) -> list[Any]:
    return list({**dict(d), k: v}.items())


def _lookup(d: list[Any], k: Any) -> Any:
    if k not in dict(d):
        raise Stop("key")
    return dict(d)[k]


def _pop(xs: list[Any]) -> tuple[list[Any], Any]:
    if not xs:
        raise Stop("index")
    return xs[:-1], xs[-1]


def _pop_first(xs: list[Any]) -> tuple[list[Any], Any]:
    if not xs:
        raise Stop("index")
    return xs[1:], xs[0]


def _insert(xs: list[Any], i: int, x: Any) -> list[Any]:
    made = list(xs)
    made.insert(i, x)
    return made


def _whole(kind: str, a: int, b: int) -> int:
    if b < 0:
        raise Stop("other:fraction" if kind == "pow" else "value")
    return a**b if kind == "pow" else a << b if kind == "shl" else a >> b


def _extreme(which: Any, xs: list[int]) -> int:
    if not xs:
        raise Stop("value")
    return which(xs)


def _range(a: int, b: int, step: int) -> list[int]:
    if step == 0:
        raise Stop("value")
    return list(range(a, b, step))


def _byte(value: int) -> int:
    if not 0 <= value < 256:
        raise Stop("value")
    return value


def _translate(data: list[int], table: list[int]) -> list[int]:
    if len(table) != 256:
        raise Stop("value")
    return [table[b] for b in data]


def _slice_set(xs: list[Any], a: int | None, b: int | None, ys: list[Any]) -> list[Any]:
    made = list(xs)
    made[a:b] = ys
    return made


def _set_step(xs: list[Any], a: int | None, b: int | None, step: int, ys: list[Any], octets: bool = False) -> list[Any]:
    """`xs[a:b:step] = ys` with a step above 1. Nothing assigned to a bytearray deletes the items, and to a list it is an error."""
    made = list(xs)
    if octets and not ys:
        del made[a:b:step]
        return made
    if len(made[a:b:step]) != len(ys):
        raise Stop("value")
    made[a:b:step] = ys
    return made


def _set_any_step(xs: list[Any], a: int | None, b: int | None, step: int, ys: list[Any]) -> list[Any]:
    """`xs[a:b:step] = ys` on a bytearray, whatever number the step is."""
    if step == 0:
        raise Stop("value")
    return _slice_set(xs, a, b, ys) if step == 1 else _set_step(xs, a, b, step, ys, octets=True)


def _div(a: float, b: float) -> float:
    """IEEE division, as JavaScript does it."""
    try:
        return a / b
    except ZeroDivisionError:
        if a == 0 or a != a:
            return float("nan")
        import math

        return math.copysign(float("inf"), math.copysign(1, a) * math.copysign(1, b))


PURE: dict[str, Any] = {
    "iadd": lambda a, b: a + b, "isub": lambda a, b: a - b, "imul": lambda a, b: a * b, "ineg": lambda a: -a, "iabs": abs,
    "imax": max, "imin": min, "ifloordiv": lambda a, b: a // b, "imod": lambda a, b: a % b,
    "ieq": lambda a, b: a == b, "ilt": lambda a, b: a < b, "ile": lambda a, b: a <= b, "ofint": float,
    "fadd": lambda a, b: a + b, "fsub": lambda a, b: a - b, "fmul": lambda a, b: a * b, "fdiv": _div, "pydiv": lambda a, b: a / b,
    "fneg": lambda a: -a, "fabs": abs, "pyfmax": max, "pyfmin": min,
    "feq": lambda a, b: a == b, "flt": lambda a, b: a < b, "fle": lambda a, b: a <= b,
    "isum": sum, "maxints": lambda xs: _extreme(max, xs), "minints": lambda xs: _extreme(min, xs),
    "seq": lambda a, b: a == b, "beq": lambda a, b: a == b, "concat": lambda a, b: a + b, "intstr": str,
    "join": lambda s, xs: s.join(xs), "sortedstr": sorted, "not": lambda a: not a, "len": len, "append": lambda a, b: a + b,
    "reverse": lambda xs: xs[::-1], "pyget": lambda xs, i: _get(xs, i, "index"), "jsget": lambda xs, i: _get(xs, i, "undef"),
    "slice": lambda xs, a, b: xs[a:b], "range": lambda a, b: list(range(a, b)), "rangestep": _range,
    "enum": lambda xs: list(enumerate(xs)), "zip": lambda a, b: list(zip(a, b, strict=False)),
    "dictget?": lambda d, k: dict(d).get(k), "dictget": _lookup, "dicthas": lambda d, k: k in dict(d), "dictset": _set,
    "dictsetdefault": lambda d, k, v: d if k in dict(d) else _set(d, k, v),
    "dictitems": list, "dictkeys": lambda d: [k for k, _ in d], "dictvalues": lambda d: [v for _, v in d], "dictlen": len,
    "repeat": lambda x, n: [x] * n, "repeats": lambda xs, n: xs * n, "geq": lambda a, b: a == b, "listhas": lambda xs, x: x in xs, "sortedints": sorted,
    "ipowv": lambda a, b: _whole("pow", a, b), "ishlv": lambda a, b: _whole("shl", a, b), "ishrv": lambda a, b: _whole("shr", a, b), "popfirst": _pop_first, "insert": _insert,
    "toseq": tuple, "unseq": list, "poplast": _pop, "strlen": len, "ipow": lambda a, b: a**b, "ishr": lambda a, b: a >> b, "imodlit": lambda a, b: a % b,
    "iand": lambda a, b: a & b, "ior": lambda a, b: a | b, "ixor": lambda a, b: a ^ b, "tobyte": _byte, "translate": _translate,
    "slicestep": lambda xs, a, b, step: xs[a:b:step], "sliceset": _slice_set, "setstep": _set_step, "setstepbytes": lambda *args: _set_step(*args, octets=True), "setanystepbytes": _set_any_step,
}  # fmt: skip


def _exact(value: int, t: str) -> int:
    """Signed C++ arithmetic: undefined when the result doesn't fit."""
    low, high = limits(t)
    if not low <= value <= high:
        raise Stop("ub")
    return value


def _toward_zero(a: int, b: int, kind: str) -> tuple[int, int]:
    if b == 0:
        raise Stop(kind)
    q = abs(a) // abs(b)
    q = q if (a < 0) == (b < 0) else -q
    return q, a - b * q


def _shift(t: str, a: int, n: int, left: bool) -> int:
    if not 0 <= n < MACHINE[t][0]:
        raise Stop("ub")
    return wrap(a << n, t) if left else a >> n


def _filled(n: int, x: Any) -> list[Any]:
    if n < 0:
        raise Stop("value")
    return [x] * n


def _c_rem(t: str, a: int, b: int) -> int:
    q, r = _toward_zero(a, b, "ub")
    _exact(q, t)
    return r


# Fixed-size integers. The first argument is the type of the first operand.
FIXED: dict[str, Any] = {
    "madd": lambda t, a, b: wrap(a + b, t), "msub": lambda t, a, b: wrap(a - b, t), "mmul": lambda t, a, b: wrap(a * b, t),
    "mneg": lambda t, a: wrap(-a, t), "mand": lambda t, a, b: a & b, "mor": lambda t, a, b: a | b, "mxor": lambda t, a, b: a ^ b,
    "mnot": lambda t, a: wrap(~a, t), "mmax": lambda t, a, b: max(a, b), "mmin": lambda t, a, b: min(a, b),
    "mshl": lambda t, a, b: wrap(a << b % MACHINE[t][0], t), "mshr": lambda t, a, b: a >> b % MACHINE[t][0],
    "mushr": lambda t, a, b: wrap(a % (1 << MACHINE[t][0]) >> b % MACHINE[t][0], t),
    "cadd": lambda t, a, b: _exact(a + b, t), "csub": lambda t, a, b: _exact(a - b, t), "cmul": lambda t, a, b: _exact(a * b, t),
    "cneg": lambda t, a: _exact(-a, t), "cdiv": lambda t, a, b: _exact(_toward_zero(a, b, "ub")[0], t), "crem": _c_rem,
    "cshl": lambda t, a, n: _shift(t, a, n, True), "cshr": lambda t, a, n: _shift(t, a, n, False),
    "jdiv": lambda t, a, b: wrap(_toward_zero(a, b, "zeroDiv")[0], t), "jrem": lambda t, a, b: _toward_zero(a, b, "zeroDiv")[1],
    "meq": lambda t, a, b: a == b, "mlt": lambda t, a, b: a < b, "mle": lambda t, a, b: a <= b,
    "mrange": lambda t, a, b: list(range(a, b)), "mrangedown": lambda t, a, b: list(range(a, b, -1)),
    "msorted": lambda t, xs: sorted(xs), "filled": lambda t, n, x: _filled(n, x),
}  # fmt: skip
