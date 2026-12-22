"""Python to the shared form.

Anything outside the supported subset raises Unsupported with a message that says what to change.
Being strict here is what keeps the proof honest: a wrong translation would prove the wrong thing.
"""

from __future__ import annotations

import ast
import copy
from pathlib import Path
from typing import Any

from ..ir import OPS, Expr, Stmt, Type, Unsupported, comparable, lit, none, op, show_type, var, walk

COMPARE = {ast.Eq: "eq", ast.NotEq: "ne", ast.Lt: "lt", ast.LtE: "le", ast.Gt: "gt", ast.GtE: "ge"}
BITS = {ast.BitAnd: "iand", ast.BitOr: "ior", ast.BitXor: "ixor"}
ARITH = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul"}
FRESH_CALLS = {"list", "sorted", "dict", "bytes", "bytearray"}
BYTES, BYTEARRAY = ["seq", "u8"], ["list", "u8"]
MAX_EXACT = 2**53
CHANGES = ("append", "extend", "setdefault", "pop", "insert", "reverse", "sort", "remove", "clear", "update", "popitem")
UNKNOWN = "unknown"
RAISES = {"ZeroDivisionError": "zeroDiv", "KeyError": "key", "IndexError": "index", "ValueError": "value", "OverflowError": "value"}
INTEGERS: Expr = {"k": "lit", "t": "ZZ", "v": 0}
NOTHING = INTEGERS  # what a function without a return value gives: the type with one value
# What SymPy's ring of integers does, in terms of its arguments. Checked against the real ring by the translation tests.
YES = (
    "has_CharacteristicZero has_assoc_Field has_assoc_Ring is_ConjugateDomain is_Exact is_IntegerRing is_Numerical is_PID is_Ring is_Simple is_ZZ"
)
NO = (
    "is_Algebraic is_AlgebraicField is_CC is_ComplexField is_Composite is_Cyclotomic is_CyclotomicField is_EX is_EXRAW is_FF is_Field is_FiniteExtension is_FiniteField is_Frac"
    " is_FractionField is_GaussianField is_GaussianRing is_Poly is_PolynomialRing is_QQ is_QQ_I is_RR is_RationalField is_RealField is_RingExtension is_SymbolicDomain is_SymbolicRawDomain is_ZZ_I"
)
RING_VALUES = {"zero": 0, "one": 1, **dict.fromkeys(YES.split(), True), **dict.fromkeys(NO.split(), False)}
RING_CALLS = {
    "quo": "$1 // $2", "rem": "$1 % $2", "div": "($1 // $2, $1 % $2)", "is_one": "$1 == 1", "is_zero": "not $1", "is_negative": "$1 < 0", "is_positive": "$1 > 0",
    "is_nonnegative": "$1 >= 0", "is_nonpositive": "$1 <= 0", "abs": "abs($1)", "neg": "-$1", "pos": "$1", "add": "$1 + $2", "sub": "$1 - $2", "mul": "$1 * $2",
    "canonical_unit": "(-1 if $1 < 0 else 1)", "sum": "sum($1)", "numer": "$1", "denom": "1",
}  # fmt: skip


def fail(node: ast.AST | None, message: str) -> Unsupported:
    where = f"line {node.lineno}: " if node is not None and hasattr(node, "lineno") else ""
    text = f" [{ast.unparse(node)[:80]}]" if isinstance(node, ast.expr | ast.stmt) else ""
    return Unsupported(f"{where}{message}{text}")


class Externs:
    """Outside functions the proof treats as unknown, found by a source pattern such as
    `hashlib.sha256($1.encode()).hexdigest()`."""

    def __init__(self, specs: list[dict[str, Any]]) -> None:
        self.specs = specs
        self.patterns = [ast.parse(s["pattern"].replace("$", "__arg"), mode="eval").body for s in specs]

    def find(self, node: ast.expr) -> tuple[dict[str, Any], list[ast.expr]] | None:
        for spec, pattern in zip(self.specs, self.patterns, strict=True):
            found: dict[int, ast.expr] = {}
            if self._same(pattern, node, found):
                return spec, [found[i] for i in sorted(found)]
        return None

    def _same(self, pattern: Any, node: Any, found: dict[int, ast.expr]) -> bool:
        if isinstance(pattern, ast.Name) and pattern.id.startswith("__arg"):
            found[int(pattern.id[5:])] = node
            return isinstance(node, ast.expr) and not isinstance(node, ast.Starred)
        if type(pattern) is not type(node):
            return False
        if isinstance(pattern, ast.AST):
            return all(
                self._same(getattr(pattern, f, None), getattr(node, f, None), found)
                for f in pattern._fields
                if f not in ("ctx", "kind")
            )
        if isinstance(pattern, list):
            return len(pattern) == len(node) and all(self._same(p, n, found) for p, n in zip(pattern, node, strict=True))
        return pattern == node


class Program:
    """The source files one function can see."""

    def __init__(self, sources: list[str], externs: list[dict[str, Any]]) -> None:
        self.structs: dict[str, list[tuple[str, Type, ast.expr | None]]] = {}
        self.typed_dicts: set[str] = set()
        self.functions: dict[str, ast.FunctionDef] = {}
        self.called: dict[tuple[str, str], str] = {}  # which function each call means, for Origins
        self.externs = Externs(externs)
        self.extern_specs = externs
        classes = []
        for source in sources:
            for node in ast.parse(source).body:
                if isinstance(node, ast.ClassDef):
                    classes.append(node)
                    self.structs[node.name] = []
                    if any(ast.unparse(b).endswith("TypedDict") for b in node.bases):
                        self.typed_dicts.add(node.name)
                elif isinstance(node, ast.FunctionDef):
                    self.functions[node.name] = node
        for node in classes:
            self.structs[node.name] = [
                (s.target.id, self.type_of(s.annotation), s.value)
                for s in node.body
                if isinstance(s, ast.AnnAssign) and isinstance(s.target, ast.Name)
            ]

    def type_of(self, node: ast.expr | None) -> Type:
        if node is None:
            raise Unsupported("every parameter and return value needs a type hint")
        if isinstance(node, ast.Constant) and node.value is None:
            return "ZZ"  # nothing: the type with one value
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            return self.type_of(ast.parse(node.value, mode="eval").body)
        if isinstance(node, ast.Name):
            if node.id in ("int", "float", "bool", "str"):
                return node.id
            if node.id in self.structs:
                return ["rec", node.id]
            if node.id in ("bytes", "bytearray"):
                return BYTES if node.id == "bytes" else BYTEARRAY
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
            sides = [node.left, node.right]
            rest = [s for s in sides if not (isinstance(s, ast.Constant) and s.value is None)]
            if len(rest) == 1:
                return ["opt", self.type_of(rest[0])]
        if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name):
            parts = node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
            name = node.value.id.lower()
            if name in ("list", "sequence", "iterable") and len(parts) == 1:
                return ["list", self.type_of(parts[0])]
            if name == "optional":
                return ["opt", self.type_of(parts[0])]
            if name == "tuple" and len(parts) >= 2 and not any(isinstance(p, ast.Constant) for p in parts):
                return ["tuple", *(self.type_of(p) for p in parts)]
            if name in ("dict", "defaultdict") and len(parts) == 2:
                key = self.type_of(parts[0])
                if not key_type(key):
                    raise fail(node, "dictionary keys must be int, str, bool or a tuple of those")
                return ["dict", key, self.type_of(parts[1])]
        raise fail(node, "unknown type hint")

    # A big repo has many files, so finding a name depends on who asks. RepoProgram in repo.py overrides these four.

    def find(self, owner: str, name: str) -> str | None:
        """The key in `functions` of the function that `name` means inside `owner`."""
        return name if name in self.functions else None

    def signature(self, key: str) -> tuple[list[list[Any]], Type]:
        node = self.functions[key]
        return [[p.arg, self.type_of(p.annotation)] for p in node.args.args], self.type_of(node.returns)

    def instance(self, key: str, given: Any) -> str:
        """The version of a function that fits a call. Only big repos have functions that are used with several types."""
        return key

    def constant(self, owner: str, name: str) -> Expr | None:
        """A module-level name that never changes."""
        return None

    def plainer(self, node: ast.expr) -> tuple[ast.expr, Type] | None:
        """A simpler expression that means the same for one type, such as `n` for `as_int(n)` on an int."""
        return None

    def warns(self, owner: str, name: str) -> str | None:
        """Whether this function only writes a warning. Gives the name of the module that asks, for `__name__`."""
        return None

    def exception(self, owner: str, name: str) -> str | None:
        """The kind of failure that raising this class gives."""
        return RAISES.get(name)

    def translate(self, target: str) -> dict[str, Any]:
        """Translate a function and every helper it calls. Helpers come first."""
        self.special: dict[tuple[str, str], str] = {}
        done = self.ready = {}
        order: list[str] = []
        active: list[str] = []
        self.warner = target if getattr(self, "keeps_warnings", False) else None

        def visit(name: str) -> dict[str, Any]:
            if name in done:
                return done[name]
            if name in active:
                raise Unsupported(f"{name} and {active[-1]} call each other; that is not supported yet")
            if name not in self.functions:
                raise Unsupported(f"{name} is not a function in this file, a known outside function or a supported built-in")
            active.append(name)
            try:
                result = Function(self, self.functions[name], visit, name).build()
            finally:
                active.pop()
            done[name] = result
            order.append(name)
            return result

        if visit(target)["ret"] == "ZZ":
            raise Unsupported(f"{target} gives nothing back")
        fns = [done[name] for name in order]
        return {
            "lang": "python",
            "target": target,
            "structs": {n: [[f, t] for f, t, _ in fields] for n, fields in self.structs.items()},
            "externs": {s["name"]: {"args": s["args"], "ret": s["ret"], "raises": s["raises"]} for s in self.extern_specs},
            "fns": fns,
        }


class Learned(Exception):  # noqa: N818 - not an error, a restart
    """The type of a list that began as a bare `[]`."""

    def __init__(self, name: str, kind: Type) -> None:
        super().__init__(name)
        self.name = name
        self.kind = kind


class Env:
    """Types of the variables in scope, and what narrowing has shown about optional values."""

    def __init__(self, types: dict[str, Type], narrowed: dict[str, Expr] | None = None) -> None:
        self.types = types
        self.narrowed = narrowed or {}

    def copy(self) -> Env:
        return Env(dict(self.types), dict(self.narrowed))

    def bind(self, name: str, type_: Type) -> Env:
        env = self.copy()
        env.types[name] = type_
        env.narrowed = {k: v for k, v in env.narrowed.items() if name not in _names(k)}
        return env

    def narrow(self, node: ast.expr, value: Expr) -> Env:
        env = self.copy()
        env.narrowed[ast.unparse(node)] = value
        return env


def _names(text: str) -> set[str]:
    return {n.id for n in ast.walk(ast.parse(text, mode="eval")) if isinstance(n, ast.Name)}


class Function:
    def __init__(self, program: Program, node: ast.FunctionDef, visit: Any, key: str) -> None:
        self.program = program
        self.node = node
        self.key = key
        self.visit = visit
        self.counter = 0

    def fresh(self, hint: str) -> str:
        self.counter += 1
        return f"{hint}'{self.counter}"

    def build(self) -> dict[str, Any]:
        node = self.node
        if node.decorator_list:
            raise fail(None, f"{node.name}: decorators are not supported")
        a = node.args
        if a.vararg or a.kwarg or a.kwonlyargs or a.posonlyargs:
            raise Unsupported(f"{node.name}: only plain parameters are supported")
        params, self.ret = self.program.signature(self.key)
        for p, default in zip(a.args[len(a.args) - len(a.defaults) :], a.defaults, strict=True):
            if not isinstance(default, ast.Constant) and not (isinstance(default, ast.UnaryOp) and isinstance(default.operand, ast.Constant)):
                raise Unsupported(f"{node.name}: the default of {p.arg} must be a plain constant")
        body = [s for s in node.body if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant)) and not isinstance(s, ast.ImportFrom)]
        self.params = params
        self.learned: dict[str, Type] = {}
        self.warned = self.key == self.program.warner  # its warnings are part of what it gives back
        if self.warned:
            if self.ret == UNKNOWN:
                raise Unsupported(f"{node.name}: a function that writes warnings needs a return type")
            self.ret = ["tuple", self.ret, ["list", "str"]]
        while True:
            try:
                return self.attempt(params, body)
            except Learned as found:
                if found.name in self.learned or UNKNOWN in str(found.kind):
                    raise Unsupported(f"{node.name}: {found.name} holds items of different types") from found
                self.learned[found.name] = found.kind

    def attempt(self, params: list[list[Any]], body: list[ast.stmt]) -> dict[str, Any]:
        node, stated = self.node, self.ret
        if self.warned:
            self.warnings = var("warned'", ["list", "str"])
        # A function that gives nothing back is a check: all it can do is fail.
        self.silent = not any(isinstance(n, ast.Return) and n.value is not None for n in ast.walk(node))
        if self.silent:
            self.ret = stated = "ZZ"
        self.counter = 0
        self.folded: set[int] = set()  # `if` statements whose test has a fixed answer
        if stated == UNKNOWN:
            try:
                self.ret = self.returned(params, body)
            except Learned:
                self.ret = UNKNOWN
                raise
        self.aliasing = Aliasing(self.program, node, self.key)
        env = Env(dict(params))
        if self.warned:
            env = env.bind(self.warnings["n"], self.warnings["t"])
        statements, falls = self.block(body, env, in_loop=False)
        if self.warned:
            statements.insert(0, {"s": "let", "n": self.warnings["n"], "e": {"k": "list", "es": [], "t": self.warnings["t"]}})
        if falls is not None and not self.silent:
            raise Unsupported(f"{node.name}: every path must end in return")
        if falls is not None:
            statements.append({"s": "ret", "e": NOTHING})
        self.aliasing.check()
        return {"name": self.key, "params": params, "ret": self.ret, "body": statements}

    def returned(self, params: list[list[Any]], body: list[ast.stmt]) -> Type:
        """The return type when nothing states it: what the return statements give."""
        self.aliasing = Aliasing(self.program, self.node, self.key)
        self.found: list[Type] = []
        self.block(body, Env(dict(params)), in_loop=False)
        self.ret = UNKNOWN
        kinds = [t for t in self.found if t != ["list", UNKNOWN]]
        return join_types(kinds, self.node)

    # Statements. block() returns the statements and the scope after them, or None if they never fall through.

    def block(self, body: list[ast.stmt], env: Env, in_loop: bool) -> tuple[list[Stmt], Env | None]:
        out: list[Stmt] = []
        for index, node in enumerate(body):
            named = first_named(node.test) if isinstance(node, ast.If) else None
            if named is not None:  # `if (n := len(xs)) < 3:` is `n = len(xs)` and then the test
                made, env = self.assign(named.target, self.noted(ast.copy_location(ast.Assign([named.target], named.value), node), named.value, env, env.types.get(named.target.id)), env)
                out += made
                node = replaced(node, named)
            if isinstance(node, ast.If):
                made, env2 = self.if_statement(node, env, in_loop)
                out += made
            else:
                made, env2 = self.statement(node, env, in_loop)
                out += made
            if env2 is None:
                if index + 1 < len(body) and id(node) not in self.folded:
                    raise fail(body[index + 1], "this can never run")
                return out, None
            env = env2
        return out, env

    def if_statement(self, node: ast.If, env: Env, in_loop: bool) -> tuple[list[Stmt], Env | None]:
        if not self.tests_option(node.test, env):
            fixed = fold(self.condition(node.test, env))
            if fixed is not None:
                self.folded.add(id(node))
                # Such as `if K.is_QQ:` when K is the ring of integers. The other side can never run.
                return self.block(node.body if fixed else node.orelse, env, in_loop)
        ends: list[Env | None] = []

        def then(e: Env) -> list[Stmt]:
            made, after = self.block(node.body, e, in_loop)
            ends.append(after)
            return made

        def other(e: Env) -> list[Stmt]:
            made, after = self.block(node.orelse, e, in_loop)
            ends.append(after)
            return made

        made = self.branch(node.test, env, then, other, statement=True)
        alive = [e for e in ends if e is not None]
        if not alive:
            return made, None
        types = {n: t for n, t in alive[0].types.items() if all(e.types.get(n) == t for e in alive)}
        # Keep a narrowing only when every way through agrees on it, for example after `if x is None: return`.
        narrowed = {k: v for k, v in alive[0].narrowed.items() if all(e.narrowed.get(k) == v for e in alive)}
        return made, Env(types, narrowed)

    def statement(self, node: ast.stmt, env: Env, in_loop: bool) -> tuple[list[Stmt], Env | None]:
        if isinstance(node, ast.Return):
            if node.value is None:
                if self.silent:
                    return [{"s": "ret", "e": NOTHING}], None
                raise fail(node, "return needs a value")
            if self.ret == UNKNOWN:
                if empty_list(node.value):
                    self.found.append(["list", UNKNOWN])
                    return [{"s": "ret", "e": lit(0)}], None
                try:
                    self.found.append(self.expr(node.value, env)["t"])
                except Unsupported as error:
                    if "give an empty list a type" not in str(error):
                        raise
                return [{"s": "ret", "e": lit(0)}], None  # this pass only collects types
            if self.warned:
                return [{"s": "ret", "e": {"k": "tup", "es": [self.expr(node.value, env, self.ret[1]), self.warnings], "t": self.ret}}], None
            return [{"s": "ret", "e": self.expr(node.value, env, None if self.ret == UNKNOWN else self.ret)}], None
        if isinstance(node, ast.Continue):
            return [{"s": "cont"}], None
        if isinstance(node, ast.Break):
            return [{"s": "break"}], None
        if isinstance(node, ast.Pass):
            return [], env
        if isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and node.value is not None:
            type_ = self.program.type_of(node.annotation)
            return self.assign(node.target, self.noted(node, node.value, env, type_), env)
        if isinstance(node, ast.Raise):
            kind, first = self.raised(node, env)
            return [*first, {"s": "ret", "e": {"k": "fail", "kind": kind, "t": self.ret}}], None
        if isinstance(node, ast.Assign) and len(node.targets) > 1 and all(isinstance(t, ast.Name) for t in node.targets):
            # a = b = value: one value, then names for it.
            out, env = self.assign(node.targets[0], self.noted(node, node.value, env, env.types.get(node.targets[0].id)), env)
            self.aliasing.chained.append(({t.id for t in node.targets if isinstance(t, ast.Name)}, env.types[node.targets[0].id]))
            for target in node.targets[1:]:
                made, env = self.assign(target, var(node.targets[0].id, env.types[node.targets[0].id]), env)
                out += made
            return out, env
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            target = node.targets[0]
            want = env.types.get(target.id, self.learned.get(target.id)) if isinstance(target, ast.Name) else None
            if isinstance(target, ast.Name) and want is None and (empty_list(node.value) and isinstance(node.value, ast.List) or ast.unparse(node.value) == "list()"):
                want = ["list", UNKNOWN]
            if isinstance(target, ast.Subscript | ast.Attribute):
                return self.store(target, node.value, env)
            if isinstance(target, ast.Name) and is_pop(node.value):
                return self.pop(target, node.value, env)
            if isinstance(target, ast.Tuple) and any(isinstance(t, ast.Subscript) for t in target.elts):
                return self.store_many(target, node, env)
            return self.assign(target, self.noted(node, node.value, env, want), env)
        if isinstance(node, ast.AugAssign):
            if isinstance(node.target, ast.Name):
                value = ast.copy_location(ast.BinOp(node.target, node.op, node.value), node)
                kind = env.types.get(node.target.id)
                if isinstance(kind, list) and kind[0] == "list" and isinstance(node.op, ast.Add):
                    self.aliasing.lists.add(node.target.id)
                    if kind == BYTEARRAY and self.peek(node.value, env) not in (BYTES, BYTEARRAY):
                        raise fail(node, "add bytes or a bytearray here")
                    call = ast.copy_location(ast.Call(ast.Attribute(node.target, "extend", ast.Load()), [node.value], []), node)
                    return self.effect(call, env)
                if isinstance(kind, list) and kind[0] != "seq":
                    raise fail(node, "this change to a list or dictionary is not supported")
                return self.assign(node.target, self.expr(value, env, env.types.get(node.target.id)), env)
            value = ast.copy_location(ast.BinOp(copy.deepcopy(node.target), node.op, node.value), node)
            return self.store(node.target, value, env)
        if isinstance(node, ast.For) and node.orelse:
            return self.for_else(node, env, in_loop)
        if isinstance(node, ast.For):
            return self.for_loop(node, env), self.after_loop(node, env)
        if isinstance(node, ast.While):
            return self.while_loop(node, env)
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Call):
            if is_pop(node.value):
                return self.pop(None, node.value, env)
            home = self.program.warns(self.key, node.value.func.id) if isinstance(node.value.func, ast.Name) else None
            if home is not None:
                return self.warning(node.value, home), env
            called = self.program.find(self.key, node.value.func.id) if isinstance(node.value.func, ast.Name) else None
            if called is not None:
                return [{"s": "let", "n": self.fresh("did"), "e": self.user_call(called, node.value, env)}], env
            return self.effect(node.value, env)
        raise fail(node, f"{type(node).__name__} statements are not supported")

    def warning(self, call: ast.Call, home: str) -> list[Stmt]:
        """A fixed text that is written to the log. What was written becomes part of the answer, so a rewrite must write the same."""
        if not self.warned:
            raise fail(call, "only the function itself may write a warning")

        def text(node: ast.expr) -> str:
            if isinstance(node, ast.Name) and node.id == "__name__":
                return home
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                return node.value
            raise fail(node, "a warning must be a fixed text")

        parts = [text(a) for a in call.args] + [f"{k.arg}={text(k.value)}" for k in call.keywords]
        line = {"k": "list", "es": [lit(" | ".join(parts))], "t": self.warnings["t"]}
        return [{"s": "let", "n": self.warnings["n"], "e": op("append", self.warnings, line)}]

    def raised(self, node: ast.Raise, env: Env) -> tuple[str, list[Stmt]]:
        """The kind of a `raise`. The text is not modelled, so building it must be harmless, or be worked out first in case it fails."""
        call = node.exc
        parts = []
        if isinstance(call, ast.Call):
            parts, call = [*call.args, *(k.value for k in call.keywords)], call.func
        kind = self.program.exception(self.key, call.id) if isinstance(call, ast.Name) else None
        if kind is None:
            raise fail(node, "this exception is not supported")
        first: list[Stmt] = []
        plain: list[ast.expr] = []
        for part in parts:
            if not isinstance(part, ast.JoinedStr):
                plain.append(part)
                continue
            for piece in part.values:
                if isinstance(piece, ast.FormattedValue) and not isinstance(piece.value, ast.Name) and piece.format_spec is None:
                    first.append({"s": "let", "n": self.fresh("said"), "e": self.expr(piece.value, env)})
                else:
                    plain.append(piece)
        for n in (x for part in plain for x in ast.walk(part)):
            if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load) and n.id not in env.types and n.id != "len" and self.program.constant(self.key, n.id) is None:
                raise fail(node, f"{n.id} is not defined on every path to here")
            if isinstance(n, ast.Name) and n.id == "len":
                continue
            harmless = isinstance(n, ast.Name | ast.Constant | ast.JoinedStr | ast.FormattedValue | ast.Tuple | ast.BinOp) or (
                isinstance(n, ast.Call) and ((isinstance(n.func, ast.Name) and n.func.id == "len") or (isinstance(n.func, ast.Attribute) and n.func.attr == "format" and isinstance(n.func.value, ast.Constant)))
            ) or (isinstance(n, ast.Attribute) and n.attr == "format" and isinstance(n.value, ast.Constant))
            if isinstance(n, ast.expr) and not harmless or (
                isinstance(n, ast.BinOp) and not isinstance(n.op, ast.Mod | ast.Add)
            ):
                raise fail(node, "keep the text of an exception simple")
        return kind, first

    def pop(self, target: ast.Name | None, call: ast.Call, env: Env) -> tuple[list[Stmt], Env]:
        """x = xs.pop()"""
        owner = call.func.value  # type: ignore[attr-defined]
        if not isinstance(owner, ast.Name) or self.peek(owner, env)[0] != "list":
            raise fail(call, "pop is supported as xs.pop() on a list variable")
        kind = env.types[owner.id]
        name = self.fresh("pop")
        both = ["tuple", kind, kind[1]]
        out: list[Stmt] = [{"s": "let", "n": name, "e": op("popfirst" if call.args else "poplast", var(owner.id, kind))}]
        out.append({"s": "let", "n": owner.id, "e": {"k": "proj", "e": var(name, both), "i": 0, "t": kind}})
        env = env.bind(name, both).bind(owner.id, kind)
        if target is not None:
            made, env = self.assign(target, as_number({"k": "proj", "e": var(name, both), "i": 1, "t": kind[1]}), env)
            out += made
        return out, env

    def store_many(self, target: ast.Tuple, node: ast.Assign, env: Env) -> tuple[list[Stmt], Env]:
        """xs[i], xs[j] = xs[j], xs[i]: every value on the right first, then the stores from left to right."""
        if not isinstance(node.value, ast.Tuple) or len(node.value.elts) != len(target.elts):
            raise fail(node, "write one value for each target")
        out: list[Stmt] = []
        names = []
        for element in node.value.elts:
            name = self.fresh("part").replace("'", "_")
            made, env = self.assign(ast.copy_location(ast.Name(name, ast.Store()), node), self.expr(element, env), env)
            if self.aliasing.mutable(env.types[name]):
                raise fail(node, "a list or dictionary would get a second name here")
            out += made
            names.append(name)
        for part, name in zip(target.elts, names, strict=True):
            value = ast.copy_location(ast.Name(name, ast.Load()), node)
            made, env = self.store(part, value, env) if isinstance(part, ast.Subscript) else self.assign(part, self.expr(value, env), env)
            out += made
        return out, env

    def noted(self, statement: ast.stmt, node: ast.expr, env: Env, want: Type | None) -> Expr:
        value = self.expr(node, env, want)
        self.aliasing.assigned[id(node)] = (assigned_names(statement), node, value["t"])
        return value

    def assign(self, target: ast.expr, value: Expr, env: Env) -> tuple[list[Stmt], Env]:
        if isinstance(target, ast.Name):
            old = env.types.get(target.id)
            if old is not None and old != value["t"]:
                raise fail(target, f"{target.id} changes type from {show_type(old)} to {show_type(value['t'])}; start float totals with 0.0")
            return [{"s": "let", "n": target.id, "e": value}], env.bind(target.id, value["t"])
        if isinstance(target, ast.Tuple | ast.List):
            t = value["t"]
            if t[0] in ("list", "seq") and not any(isinstance(e, ast.Starred) for e in target.elts):
                # a, b = xs: a ValueError when the number of items is another one.
                name = self.fresh("items")
                xs = plain_list(value)
                items = [as_number({"k": "op", "op": "pyget", "as": [var(name, xs["t"]), lit(i)], "t": t[1]}) for i in range(len(target.elts))]
                both: Type = ["tuple", *(i["t"] for i in items)]
                size = op("ieq", op("len", var(name, xs["t"])), lit(len(items)))
                picked = {"k": "if", "c": size, "a": {"k": "tup", "es": items, "t": both}, "b": {"k": "fail", "kind": "value", "t": both}, "t": both}
                if len(items) > 1:
                    made, env = self.assign(target, picked, env.bind(name, xs["t"]))
                    return [{"s": "let", "n": name, "e": xs}, *made], env
            if t[0] != "tuple" or len(t) - 1 != len(target.elts):
                raise fail(target, f"can't unpack {show_type(t)} this way")
            name = self.fresh("tup")
            out: list[Stmt] = [{"s": "let", "n": name, "e": value}]
            env = env.bind(name, t)
            for i, element in enumerate(target.elts):
                part = {"k": "proj", "e": var(name, t), "i": i, "t": t[i + 1]}
                made, env = self.assign(element, part, env)
                out += made
            return out, env
        raise fail(target, "can't assign to this")

    def for_loop(self, node: ast.For, env: Env) -> list[Stmt]:
        if node.orelse:
            raise fail(node, "for/else is not supported")
        source = self.iterable(node.iter, env)
        element = source["t"][1]
        if isinstance(node.target, ast.Name):
            name, pre, inner = node.target.id, [], env.bind(node.target.id, element)
        else:
            name = self.fresh("item")
            pre, inner = self.assign(node.target, var(name, element), env.bind(name, element))
        body, _ = self.block(node.body, inner, in_loop=True)
        return [{"s": "for", "x": name, "src": source, "body": pre + body}]

    def for_else(self, node: ast.For, env: Env, in_loop: bool) -> tuple[list[Stmt], Env | None]:
        """for ... else: a flag notes whether the loop was left by a break."""
        flag = self.fresh("broke").replace("'", "_")

        class Mark(ast.NodeTransformer):
            def visit_For(self, inner: ast.For) -> ast.AST:  # noqa: N802 - a break inside belongs to that loop
                return inner

            visit_While = visit_For  # noqa: N815

            def visit_Break(self, inner: ast.Break) -> Any:  # noqa: N802
                return [ast.copy_location(ast.Assign([ast.Name(flag, ast.Store())], ast.Constant(True)), inner), inner]

        body = [Mark().visit(copy.deepcopy(s)) for s in node.body]
        flat = [s for part in body for s in (part if isinstance(part, list) else [part])]
        plain = ast.fix_missing_locations(ast.copy_location(ast.For(node.target, node.iter, flat, []), node))
        start = ast.fix_missing_locations(ast.copy_location(ast.Assign([ast.Name(flag, ast.Store())], ast.Constant(False)), node))
        after = ast.fix_missing_locations(ast.copy_location(ast.If(ast.UnaryOp(ast.Not(), ast.Name(flag, ast.Load())), node.orelse, []), node))
        return self.block([start, plain, after], env, in_loop)

    def while_loop(self, node: ast.While, env: Env) -> tuple[list[Stmt], Env | None]:
        """A while loop is a loop without end that breaks when its test fails."""
        if node.orelse:
            raise fail(node, "while/else is not supported")
        endless = isinstance(node.test, ast.Constant) and bool(node.test.value)
        if endless:
            body, _ = self.block(node.body, env, in_loop=True)
        else:
            choice = ast.copy_location(ast.If(node.test, node.body, [ast.copy_location(ast.Break(), node)]), node)
            body, _ = self.if_statement(choice, env, in_loop=True)
        made: list[Stmt] = [{"s": "while", "body": body}]
        if endless and not own_breaks(node.body):
            return [*made, {"s": "ret", "e": {"k": "fail", "kind": "diverge", "t": self.ret}}], None
        return made, self.after_loop(node, env)

    def after_loop(self, node: ast.For | ast.While, env: Env) -> Env:
        """Loop variables and names first set inside the loop are out of scope afterwards."""
        changed = {n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
        changed |= {r for r in map(root_name, self.aliasing.changes(node)) if r}
        after = env
        for name in changed & set(env.types):
            after = after.bind(name, env.types[name])
        return after

    def effect(self, call: ast.Call, env: Env) -> tuple[list[Stmt], Env]:
        """Calls that change a list or dictionary: append, extend, setdefault(...).append."""
        f = call.func
        if not isinstance(f, ast.Attribute) or call.keywords:
            raise fail(call, "a call on its own line must be append, extend or setdefault")
        if f.attr in ("append", "extend") and len(call.args) == 1:
            owner = f.value
            pre: list[Stmt] = []
            if isinstance(owner, ast.Call) and isinstance(owner.func, ast.Attribute) and owner.func.attr == "setdefault" and len(owner.args) == 2:
                pre, env = self.effect(owner, env)
                owner = ast.copy_location(ast.Subscript(owner.func.value, owner.args[0], ast.Load()), owner)
            root, change = self.path(owner, env)
            if isinstance(owner, ast.Name) and env.types[root] == ["list", UNKNOWN]:
                arg = self.expr(call.args[0], env) if f.attr == "append" else self.iterable(call.args[0], env)
                raise Learned(root, ["list", arg["t"]] if f.attr == "append" else arg["t"])

            def grow(old: Expr) -> Expr:
                if old["t"][0] != "list":
                    raise fail(call, "append works on lists only")
                arg = call.args[0]
                added = (
                    {"k": "list", "es": [self.keep(arg, env, old["t"][1])], "t": old["t"]}
                    if f.attr == "append"
                    else self.octets(arg, env) if old["t"] == BYTEARRAY else self.iterable(arg, env, old["t"])
                )
                return op("append", old, added)

            return [*pre, {"s": "let", "n": root, "e": change(grow)}], env.bind(root, env.types[root])
        if f.attr == "setdefault" and len(call.args) == 2:
            root, change = self.path(f.value, env)

            def default(old: Expr) -> Expr:
                if old["t"][0] != "dict":
                    raise fail(call, "setdefault works on dictionaries only")
                return op("dictsetdefault", old, self.expr(call.args[0], env, old["t"][1]), self.keep(call.args[1], env, old["t"][2]))

            return [{"s": "let", "n": root, "e": change(default)}], env.bind(root, env.types[root])
        if f.attr == "insert" and len(call.args) == 2:
            root, change = self.path(f.value, env)
            if isinstance(f.value, ast.Name) and env.types[root] == ["list", UNKNOWN]:
                raise Learned(root, ["list", self.expr(call.args[1], env)["t"]])

            def put(old: Expr) -> Expr:
                if old["t"][0] != "list":
                    raise fail(call, "insert works on lists only")
                at, item = self.expr(call.args[0], env, "int"), self.keep(call.args[1], env, old["t"][1])
                return op("append", {"k": "list", "es": [item], "t": old["t"]}, old) if at == lit(0) else op("insert", old, at, item)

            return [{"s": "let", "n": root, "e": change(put)}], env.bind(root, env.types[root])
        if f.attr in ("reverse", "sort") and not call.args:
            root, change = self.path(f.value, env)

            def turn(old: Expr) -> Expr:
                if old["t"] not in (["list", "int"], ["list", "str"]) and f.attr == "sort" or old["t"][0] != "list":
                    raise fail(call, "sort is supported on lists of int or str")
                return op("reverse", old) if f.attr == "reverse" else op("sortedints" if old["t"][1] == "int" else "sortedstr", old)

            return [{"s": "let", "n": root, "e": change(turn)}], env.bind(root, env.types[root])
        raise fail(call, "a call on its own line must change a list or dictionary in a way this adapter knows")

    def store(self, target: ast.expr, value: ast.expr, env: Env) -> tuple[list[Stmt], Env]:
        """d[k] = v, xs[i] = v, xs[a:b] = v and item["field"] = v."""
        first: list[Stmt] = []
        if isinstance(target, ast.Subscript):
            holder_type = self.peek(target.value, env)
            if isinstance(target.slice, ast.Slice):
                return self.store_slice(target, target.slice, holder_type, value, env)
            # Python works out the value first. That only shows when it can fail in one way and the place can fail in another.
            counter = self.counter
            goal = "u8" if holder_type == BYTEARRAY else holder_type[2] if holder_type[0] == "dict" else self.peek(target, env)
            ways = failures(self.expr(value, env, goal))
            if ways:
                ways |= failures(self.expr(target.value, env)) | ({"index"} if holder_type[0] == "list" else set())
                ways |= failures(self.expr(target.slice, env)) if holder_type[0] in ("list", "dict") else set()
            self.counter = counter
            if len(ways) > 1:
                name = self.fresh("value").replace("'", "_")
                first = [{"s": "let", "n": name, "e": self.keep(value, env, goal)}]
                env = env.bind(name, goal)
                value = ast.copy_location(ast.Name(name, ast.Load()), value)
            if holder_type[0] == "dict":
                root, change = self.path(target.value, env)

                def put(old: Expr) -> Expr:
                    return op("dictset", old, self.expr(target.slice, env, old["t"][1]), self.keep(value, env, old["t"][2]))

                return [*first, {"s": "let", "n": root, "e": change(put)}], env.bind(root, env.types[root])
        root, change = self.path(target, env)
        return [*first, {"s": "let", "n": root, "e": change(lambda old: self.keep(value, env, old["t"]))}], env.bind(root, env.types[root])

    def store_slice(self, target: ast.Subscript, part: ast.Slice, kind: Type, value: ast.expr, env: Env) -> tuple[list[Stmt], Env]:
        """xs[a:b] = ys and xs[a:b:2] = ys"""
        if kind[0] != "list" or self.aliasing.mutable(kind[1]):
            raise fail(target, "a slice can be replaced in a bytearray or a list of plain values")
        items = self.octets(value, env) if kind == BYTEARRAY else self.iterable(value, env, kind)
        if items["t"] != kind:
            raise fail(value, f"expected {show_type(kind)}, got {show_type(items['t'])}")
        any_step = kind == BYTEARRAY and part.step is not None and not isinstance(part.step, (ast.Constant, ast.UnaryOp))
        bounds, step = self.bounds(ast.Slice(part.lower, part.upper) if any_step else part, env)
        first: list[Stmt] = []
        if failures(items):
            name = self.fresh("items")
            first, items = [{"s": "let", "n": name, "e": items}], var(name, kind)
        root, change = self.path(target.value, env)

        def put(old: Expr) -> Expr:
            if any_step:
                return op("setanystepbytes", old, *bounds, self.expr(part.step, env, "int"), items)
            if step == 1:
                return op("sliceset", old, *bounds, items)
            return op("setstepbytes" if kind == BYTEARRAY else "setstep", old, *bounds, lit(step), items)

        return [*first, {"s": "let", "n": root, "e": change(put)}], env.bind(root, env.types[root])

    def bounds(self, part: ast.Slice, env: Env) -> tuple[list[Expr], int]:
        """The two ends of a slice and its step, which must be a plain number above 0."""
        step = 1
        if part.step is not None:
            if not (isinstance(part.step, ast.Constant) and type(part.step.value) is int and part.step.value > 0):
                raise fail(part.step, "the step of a slice must be a plain number above 0, or [::-1] for the whole list")
            step = part.step.value
        ends = [none("int") if b is None else {"k": "some", "e": self.expr(b, env, "int"), "t": ["opt", "int"]} for b in (part.lower, part.upper)]
        return ends, step

    def octets(self, node: ast.expr, env: Env) -> Expr:
        """Bytes, a bytearray, or whole numbers that must each fit in a byte, as a list of bytes."""
        if self.kind(node, env) in (BYTES, BYTEARRAY):
            return plain_list(self.expr(node, env))
        items = self.iterable(node, env, ["list", "int"] if isinstance(node, ast.List) else None)
        if items["t"] != ["list", "int"]:
            raise fail(node, "bytes are made from whole numbers")
        ways = failures(items["body"] if items["k"] == "map" else items) - {"value"}
        if isinstance(node, ast.GeneratorExp) and items["k"] != "map" and ways:
            raise fail(node, "make a list of these numbers first")
        # A generator is read number by number. A list is finished before the first number is stored, which shows when a later one fails.
        if items["k"] == "map" and (isinstance(node, ast.GeneratorExp) or not ways):
            return {**items, "body": self.coerce(items["body"], "u8", node), "t": BYTEARRAY}
        name = self.fresh("n")
        return {"k": "map", "x": name, "src": items, "body": self.coerce(var(name, "int"), "u8", node), "t": BYTEARRAY}

    def kind(self, node: ast.expr, env: Env) -> Type | None:
        """The type of an expression, or None for something that is only a value inside a loop, such as range(3)."""
        try:
            return None if isinstance(node, ast.GeneratorExp) else self.peek(node, env)
        except Unsupported:
            return None

    def peek(self, node: ast.expr, env: Env) -> Type:
        return self.expr(node, env)["t"]

    def path(self, node: ast.expr, env: Env) -> tuple[str, Any]:
        """The variable at the root of `a[i]["f"]`, and how to rebuild it with one part changed."""
        if isinstance(node, ast.Name):
            type_ = env.types.get(node.id)
            if type_ is None:
                raise fail(node, f"{node.id} is not defined here")
            return node.id, lambda change: change(var(node.id, type_))
        if isinstance(node, ast.Subscript):
            root, outer = self.path(node.value, env)
            key = node.slice

            def within(change: Any) -> Expr:
                def step(old: Expr) -> Expr:
                    t = old["t"]
                    if t[0] == "rec" and isinstance(key, ast.Constant):
                        kind = self.field_type(t[1], key.value, node)
                        inner = {"k": "field", "e": old, "f": key.value, "t": kind}
                        return {"k": "upd", "e": old, "f": key.value, "v": change(inner), "t": t}
                    if t[0] == "list":
                        name = self.fresh("cell")
                        body = change(var(name, t[1]))
                        return {"k": "modify", "e": old, "i": self.expr(key, env, "int"), "x": name, "body": body, "t": t}
                    if t[0] == "dict":
                        name = self.fresh("cell")
                        body = change(var(name, t[2]))
                        return {"k": "dictmodify", "e": old, "i": self.expr(key, env, t[1]), "x": name, "body": body, "t": t}
                    raise fail(node, f"can't change part of a {show_type(t)}")

                return outer(step)

            return root, within
        raise fail(node, "change a value through its variable, such as rows[-1]['total']")

    def field_type(self, struct: str, name: str, node: ast.AST) -> Type:
        for field, type_, _ in self.program.structs[struct]:
            if field == name:
                return type_
        raise fail(node, f"{struct} has no field {name}")

    # Conditions, with narrowing of optional values.

    def tests_option(self, node: ast.expr, env: Env) -> bool:
        if isinstance(node, ast.BoolOp):
            return any(self.tests_option(v, env) for v in node.values)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            return self.tests_option(node.operand, env)
        if isinstance(node, ast.Compare) and len(node.ops) == 1 and isinstance(node.ops[0], ast.Is | ast.IsNot):
            return isinstance(node.comparators[0], ast.Constant)
        if isinstance(node, ast.Name | ast.Attribute | ast.Subscript):
            t = self.peek(node, env)
            return isinstance(t, list) and t[0] == "opt"
        return False

    def branch(self, test: ast.expr, env: Env, then: Any, other: Any, statement: bool) -> Any:
        def make(kind: str, **parts: Any) -> Any:
            if statement:
                return [{"s": kind, **parts}]
            return {"k": kind, **parts, "t": parts["a" if kind == "if" else "some"]["t"]}

        if isinstance(test, ast.UnaryOp) and isinstance(test.op, ast.Not) and self.tests_option(test.operand, env):
            return self.branch(test.operand, env, other, then, statement)
        if isinstance(test, ast.BoolOp) and self.tests_option(test, env):
            rest = test.values[1] if len(test.values) == 2 else ast.copy_location(ast.BoolOp(test.op, test.values[1:]), test)
            if isinstance(test.op, ast.And):
                return self.branch(test.values[0], env, lambda e: self.branch(rest, e, then, other, statement), other, statement)
            return self.branch(test.values[0], env, then, lambda e: self.branch(rest, e, then, other, statement), statement)
        subject: ast.expr | None = None
        positive = True
        if isinstance(test, ast.Compare) and len(test.ops) == 1 and isinstance(test.ops[0], ast.Is | ast.IsNot):
            right = test.comparators[0]
            if not (isinstance(right, ast.Constant) and right.value is None):
                raise fail(test, "`is` is supported for None only")
            subject, positive = test.left, isinstance(test.ops[0], ast.IsNot)
        elif self.tests_option(test, env):
            subject = test
        if subject is not None:
            value = self.expr(subject, env)
            if value["t"][0] != "opt":
                return then(env) if positive else other(env)
            name = self.fresh("got")
            inner = env.bind(name, value["t"][1]).narrow(subject, var(name, value["t"][1]))
            yes, no = (then, other) if positive else (other, then)
            if positive and subject is test:
                filled = var(name, value["t"][1])
                truth = self.truth(filled, test)
                if truth is None:
                    some = yes(inner)
                else:
                    made = {"c": truth, "a": yes(inner), "b": no(env)}
                    some = make("if", **made)
            else:
                some = yes(inner)
            none_side = no(env)
            if statement:
                return [{"s": "match", "e": value, "v": name, "a": some, "b": none_side}]
            return {"k": "match", "e": value, "v": name, "some": some, "none": none_side, "t": some["t"]}
        return make("if", c=self.condition(test, env), a=then(env), b=other(env))

    def truth(self, value: Expr, node: ast.AST) -> Expr | None:
        """Python truth of a value; None means always true."""
        t = value["t"]
        if t == "bool":
            return value
        if t == "int":
            return op("not", op("ieq", value, lit(0)))
        if t == "float":
            return op("not", op("feq", value, lit(0.0)))
        if t == "str":
            return op("not", op("seq", value, lit("")))
        if t[0] in ("list", "seq"):
            return op("not", op("ieq", op("len", plain_list(value)), lit(0)))
        if t[0] == "dict":
            return op("not", op("ieq", op("dictlen", value), lit(0)))
        if t[0] in ("rec", "tuple"):
            return None
        raise fail(node, f"can't use {show_type(t)} as a condition")

    def condition(self, node: ast.expr, env: Env) -> Expr:
        if self.tests_option(node, env):
            return self.branch(node, env, lambda e: lit(True), lambda e: lit(False), statement=False)
        if isinstance(node, ast.BoolOp):
            parts = [self.condition(v, env) for v in node.values]
            result = parts[-1]
            for part in reversed(parts[:-1]):
                result = op("and" if isinstance(node.op, ast.And) else "or", part, result)
            return result
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Not):
            return op("not", self.condition(node.operand, env))
        value = self.expr(node, env)
        truth = self.truth(value, node)
        return lit(True) if truth is None else truth

    # Expressions.

    def keep(self, node: ast.expr, env: Env, want: Type | None = None) -> Expr:
        """Translate a value that gets stored in a container or an object."""
        value = self.expr(node, env, want)
        self.aliasing.stored[id(node)] = (node, value["t"])
        return value

    def expr(self, node: ast.expr, env: Env, want: Type | None = None) -> Expr:
        value = self.raw(node, env, want)
        return value if want is None else self.coerce(value, want, node)

    def coerce(self, value: Expr, want: Type, node: ast.AST) -> Expr:
        have = value["t"]
        if have == want:
            return value
        if want == "u8" and have == "int":
            if value["k"] == "lit" and 0 <= value["v"] < 256:
                return {**value, "t": "u8"}
            return op("tobyte", value)
        if want == "float" and have == "int":
            if value["k"] == "lit":
                if abs(value["v"]) > MAX_EXACT:
                    raise fail(node, "this number is too large to be exact as a float")
                return lit(float(value["v"]))
            return op("ofint", value)
        if isinstance(want, list) and want[0] == "opt":
            if value["k"] == "none":
                return none(want[1])
            if not (isinstance(have, list) and have[0] == "opt"):
                return {"k": "some", "e": self.coerce(value, want[1], node), "t": want}
        if isinstance(want, list) and want[0] == "seq" and isinstance(have, list) and have[0] == "tuple" and value["k"] == "tup":
            return op("toseq", {"k": "list", "es": [self.coerce(e, want[1], node) for e in value["es"]], "t": ["list", want[1]]})
        if isinstance(want, list) and want[0] == "tuple" and isinstance(have, list) and have[0] == "tuple" and len(want) == len(have) and value["k"] == "tup":
            return {"k": "tup", "es": [self.coerce(e, w, node) for e, w in zip(value["es"], want[1:], strict=True)], "t": want}
        raise fail(node, f"expected {show_type(want)}, got {show_type(have)}")

    def numbers(self, a: Expr, b: Expr, node: ast.AST) -> tuple[Expr, Expr, str]:
        if a["t"] == b["t"] == "int":
            return a, b, "int"
        if {a["t"] if isinstance(a["t"], str) else "", b["t"] if isinstance(b["t"], str) else ""} <= {"int", "float"}:
            return self.coerce(a, "float", node), self.coerce(b, "float", node), "float"
        raise fail(node, f"can't combine {show_type(a['t'])} and {show_type(b['t'])}")

    def raw(self, node: ast.expr, env: Env, want: Type | None) -> Expr:
        known = env.narrowed.get(ast.unparse(node)) if env.narrowed else None
        if known is not None:
            return known
        found = self.program.externs.find(node)
        if found is not None:
            return self.extern(found, node, env)
        plainer = self.program.plainer(node)
        if plainer is not None:
            return self.expr(plainer[0], env, plainer[1])
        method = getattr(self, f"on_{type(node).__name__.lower()}", None)
        if method is None:
            raise fail(node, f"{type(node).__name__} expressions are not supported")
        return method(node, env, want)

    def extern(self, found: tuple[dict[str, Any], list[ast.expr]], node: ast.expr, env: Env) -> Expr:
        spec, args = found
        values = [self.expr(a, env, t) for a, t in zip(args, spec["args"], strict=True)]
        if spec.get("math"):
            kind = "toint" if spec["ret"] == "int" else "fnr" if spec["raises"] else "fn"
            return {"k": kind, "n": spec["name"], "as": values, "t": spec["ret"]}
        return {"k": "ext", "n": spec["name"], "as": values, "t": spec["ret"]}

    def on_constant(self, node: ast.Constant, env: Env, want: Type | None) -> Expr:
        if node.value is None:
            if isinstance(want, list) and want[0] == "opt":
                return none(want[1])
            return none("?")
        if isinstance(node.value, bool | int | float | str):
            return lit(node.value)
        if isinstance(node.value, bytes):
            return op("toseq", {"k": "list", "es": [{**lit(b), "t": "u8"} for b in node.value], "t": BYTEARRAY})
        raise fail(node, "this constant is not supported")

    def on_name(self, node: ast.Name, env: Env, want: Type | None) -> Expr:
        if env.types.get(node.id) == ["list", UNKNOWN] and isinstance(want, list) and want[0] == "list" and UNKNOWN not in str(want):
            raise Learned(node.id, want)
        if node.id not in env.types:
            fixed = self.program.constant(self.key, node.id)
            if fixed is not None:
                return fixed
            raise fail(node, f"{node.id} is not defined on every path to here")
        return var(node.id, env.types[node.id])

    def on_unaryop(self, node: ast.UnaryOp, env: Env, want: Type | None) -> Expr:
        if isinstance(node.op, ast.Not):
            return self.condition(node, env)
        value = self.expr(node.operand, env)
        if isinstance(node.op, ast.USub) and value["t"] in ("int", "float"):
            if value["k"] == "lit":
                return lit(-value["v"]) if value["t"] == "int" else lit(-_float(value))
            return op("ineg" if value["t"] == "int" else "fneg", value)
        if isinstance(node.op, ast.Invert) and value["t"] == "int":
            return op("isub", op("ineg", value), lit(1))
        raise fail(node, "only `-` and `not` are supported here")

    def on_binop(self, node: ast.BinOp, env: Env, want: Type | None) -> Expr:
        lists = ("list", "seq")
        if isinstance(node.op, ast.Mult) and isinstance(node.left, ast.List) and len(node.left.elts) == 1:
            item = want[1] if isinstance(want, list) and want[0] == "list" else None
            one = self.keep(node.left.elts[0], env, item)
            return op("repeat", one, self.expr(node.right, env, "int"))
        near = want if isinstance(want, list) and want[0] in lists else None
        a = self.expr(node.left, env, near) if empty_list(node.left) or near else self.expr(node.left, env)
        if a["t"] == ["list", UNKNOWN] and isinstance(node.left, ast.Name):
            raise Learned(node.left.id, self.expr(node.right, env)["t"])
        octets = a["t"] in (BYTES, BYTEARRAY)
        b = self.expr(node.right, env, a["t"] if a["t"][0] in lists and isinstance(node.op, ast.Add) and not octets else None)
        if octets and isinstance(node.op, ast.Add) and b["t"] in (BYTES, BYTEARRAY):
            both = op("append", plain_list(a), plain_list(b))
            return op("toseq", both) if a["t"] == BYTES else both
        if isinstance(node.op, ast.Mult) and a["t"][0] in lists and b["t"] == "int":
            made = op("repeats", plain_list(a), b)
            return op("toseq", made) if a["t"][0] == "seq" else made
        if isinstance(node.op, ast.Add) and a["t"] == b["t"] and a["t"][0] == "seq":
            return op("toseq", op("append", plain_list(a), plain_list(b)))
        if isinstance(node.op, ast.Add) and a["t"] == b["t"] == "str":
            return op("concat", a, b)
        if isinstance(node.op, ast.Add) and a["t"] == b["t"] and a["t"][0] == "list":
            return op("append", a, b)
        a, b, kind = self.numbers(a, b, node)
        if kind == "int" and b["k"] == "lit" and b["v"] >= 0:
            if isinstance(node.op, ast.Pow):
                return op("ipow", a, b)
            if isinstance(node.op, ast.RShift):
                return op("ishr", a, b)
            if isinstance(node.op, ast.LShift):
                return op("imul", a, lit(1 << b["v"]))
            if isinstance(node.op, ast.BitAnd) and b["v"] and b["v"] & (b["v"] + 1) == 0:
                return op("imodlit", a, lit(b["v"] + 1))
        if kind == "int" and type(node.op) in (ast.Pow, ast.LShift, ast.RShift):
            return op({ast.Pow: "ipowv", ast.LShift: "ishlv", ast.RShift: "ishrv"}[type(node.op)], a, b)
        if kind == "int" and type(node.op) in BITS:
            return op(BITS[type(node.op)], a, b)
        if type(node.op) in ARITH:
            return op(("i" if kind == "int" else "f") + ARITH[type(node.op)], a, b)
        if isinstance(node.op, ast.Div):
            return op("itruediv" if kind == "int" else "pydiv", a, b)
        if kind == "int" and isinstance(node.op, ast.FloorDiv | ast.Mod):
            return op("ifloordiv" if isinstance(node.op, ast.FloorDiv) else "imod", a, b)
        raise fail(node, "this operator is not supported for these types")

    def on_boolop(self, node: ast.BoolOp, env: Env, want: Type | None) -> Expr:
        first = self.peek(node.values[0], env)
        if first == "bool" and not self.tests_option(node, env):
            return self.condition(node, env)
        if isinstance(node.op, ast.Or) and len(node.values) == 2:
            # `x or default`
            base = first[1] if isinstance(first, list) and first[0] == "opt" else first
            goal = want if want is not None and not (isinstance(want, list) and want[0] == "opt") else base
            left, right = node.values
            return self.branch(
                left, env, lambda e: self.expr(left, e, goal), lambda e: self.expr(right, e, goal), statement=False
            ) if self.tests_option(left, env) else self.plain_or(left, right, env, goal)
        return self.condition(node, env)

    def plain_or(self, left: ast.expr, right: ast.expr, env: Env, goal: Type) -> Expr:
        value = self.expr(left, env)
        truth = self.truth(value, left)
        if truth is None:
            return self.coerce(value, goal, left)
        return {"k": "if", "c": truth, "a": self.coerce(value, goal, left), "b": self.expr(right, env, goal), "t": goal}

    def on_compare(self, node: ast.Compare, env: Env, want: Type | None) -> Expr:
        if self.tests_option(node, env):
            return self.condition(node, env)
        values = [node.left, *node.comparators]
        parts = [self.compare(op_, values[i], values[i + 1], env, node) for i, op_ in enumerate(node.ops)]
        result = parts[-1]
        for part in reversed(parts[:-1]):
            result = op("and", part, result)
        return result

    def compare(self, operator: ast.cmpop, left: ast.expr, right: ast.expr, env: Env, node: ast.AST) -> Expr:
        if type(operator) in (ast.Eq, ast.NotEq, ast.Is, ast.IsNot) and isinstance(right, ast.Name) and right.id not in env.types:
            other = self.program.constant(self.key, right.id)
            if other is not None and other["t"] in ("ZZ", "domain") and self.expr(left, env)["t"] == "ZZ":
                return lit((other["t"] == "ZZ") == isinstance(operator, ast.Eq | ast.Is))
        first = self.expr(left, env)["t"] if empty_list(right) else None
        b = self.expr(right, env, first)
        if isinstance(operator, ast.In | ast.NotIn):
            if b["t"][0] in ("list", "seq", "tuple") and right_items(b) is not None:
                items = right_items(b)
                x = self.expr(left, env, items["t"][1])
                if not comparable(x["t"]):
                    raise fail(node, "`in` needs whole numbers, text or lists of those")
                if can_fail(x) and can_fail(items):
                    raise fail(node, "give one side of `in` a name first")
                found = op("listhas", items, x)
                return op("not", found) if isinstance(operator, ast.NotIn) else found
            if b["t"][0] == "dict":
                found = op("dicthas", b, self.expr(left, env, b["t"][1]))
            else:
                raise fail(node, "`in` is supported for dictionaries only")
            return op("not", found) if isinstance(operator, ast.NotIn) else found
        a = self.expr(left, env, b["t"] if empty_list(left) else None)
        kind = COMPARE.get(type(operator))
        if kind is None:
            raise fail(node, "this comparison is not supported")
        if a["t"] == b["t"] and a["t"] in ("str", "bool") and kind in ("eq", "ne"):
            same = op("seq" if a["t"] == "str" else "beq", a, b)
            return op("not", same) if kind == "ne" else same
        if a["t"] != b["t"] and kind in ("eq", "ne") and "tup" in (a["k"], b["k"]):
            a, b = (self.coerce(a, b["t"], node), b) if a["k"] == "tup" else (a, self.coerce(b, a["t"], node))
        if a["t"] == b["t"] and isinstance(a["t"], list) and comparable(a["t"]) and kind in ("eq", "ne"):
            same = op("geq", a, b)
            return op("not", same) if kind == "ne" else same
        a, b, number = self.numbers(a, b, node)
        if kind in ("gt", "ge") and can_fail(a) and can_fail(b):
            # Python works out the left side first, and so must the shared form when both can fail.
            name = self.fresh("left")
            swapped = op(("i" if number == "int" else "f") + ("lt" if kind == "gt" else "le"), b, var(name, a["t"]))
            return {"k": "let", "n": name, "e": a, "b": swapped, "t": "bool"}
        prefix = "i" if number == "int" else "f"
        if kind in ("gt", "ge"):
            a, b, kind = b, a, "lt" if kind == "gt" else "le"
        if kind == "ne":
            return op("not", op(prefix + "eq", a, b))
        return op(prefix + kind, a, b)

    def on_ifexp(self, node: ast.IfExp, env: Env, want: Type | None) -> Expr:
        goal = want
        if goal is None:
            sides: list[Type] = []

            def look(side: ast.expr) -> Any:
                def run(e: Env) -> Expr:
                    sides.append(self.expr(side, e)["t"])
                    return lit(0)

                return run

            self.branch(node.test, env, look(node.body), look(node.orelse), statement=False)
            goal = join_types(sides, node)
        return self.branch(
            node.test, env, lambda e: self.expr(node.body, e, goal), lambda e: self.expr(node.orelse, e, goal), statement=False
        )

    def on_tuple(self, node: ast.Tuple, env: Env, want: Type | None) -> Expr:
        wants = want[1:] if isinstance(want, list) and want[0] == "tuple" and len(want) - 1 == len(node.elts) else [None] * len(node.elts)
        if isinstance(want, list) and want[0] == "seq":
            return op("toseq", {"k": "list", "es": [self.keep(e, env, want[1]) for e in node.elts], "t": ["list", want[1]]})
        parts = [self.keep(e, env, w) for e, w in zip(node.elts, wants, strict=True)]
        if len(parts) == 1:
            return op("toseq", {"k": "list", "es": parts, "t": ["list", parts[0]["t"]]})
        if len(parts) < 2:
            raise fail(node, "tuples need at least two parts")
        return {"k": "tup", "es": parts, "t": ["tuple", *(p["t"] for p in parts)]}

    def on_list(self, node: ast.List, env: Env, want: Type | None) -> Expr:
        item = want[1] if isinstance(want, list) and want[0] == "list" else None
        parts = [self.keep(e, env, item) for e in node.elts]
        if not parts and item is None:
            raise fail(node, "give an empty list a type, such as `rows: list[int] = []`")
        kind = item if item is not None else join_types([p["t"] for p in parts], node)
        return {"k": "list", "es": [self.coerce(p, kind, node) for p in parts], "t": ["list", kind]}

    def on_dict(self, node: ast.Dict, env: Env, want: Type | None) -> Expr:
        if isinstance(want, list) and want[0] == "dict":
            result: Expr = {"k": "list", "es": [], "t": want}
            for key, value in zip(node.keys, node.values, strict=True):
                if key is None:
                    raise fail(node, "** is not supported")
                result = op("dictset", result, self.expr(key, env, want[1]), self.keep(value, env, want[2]))
            return result
        if node.keys and not self.program.typed_dicts and want is None and node.keys[0] is not None:
            first = ["dict", self.expr(node.keys[0], env)["t"], self.expr(node.values[0], env)["t"]]
            if key_type(first[1]):
                return self.on_dict(node, env, first)
        keys = [k.value if isinstance(k, ast.Constant) else None for k in node.keys]
        name = want[1] if isinstance(want, list) and want[0] == "rec" else None
        if name is None:
            matching = [n for n in self.program.typed_dicts if [f for f, _, _ in self.program.structs[n]] == keys]
            if len(matching) != 1:
                raise fail(node, "give an empty dictionary a type, or match one TypedDict exactly")
            name = matching[0]
        values = {k: v for k, v in zip(keys, node.values, strict=True) if isinstance(k, str)}
        fields = self.program.structs[name]
        if name not in self.program.typed_dicts or set(values) != {f for f, _, _ in fields}:
            raise fail(node, f"the keys must be exactly those of {name}")
        order = {f: t for f, t, _ in fields}
        return {"k": "rec", "r": name, "fs": {k: self.keep(v, env, order[k]) for k, v in values.items()}, "t": ["rec", name]}

    def on_attribute(self, node: ast.Attribute, env: Env, want: Type | None) -> Expr:
        owner = self.expr(node.value, env)
        t = owner["t"]
        if t == "ZZ" and node.attr in RING_VALUES:
            return lit(RING_VALUES[node.attr])
        if t[0] == "opt":
            raise fail(node, f"{ast.unparse(node.value)} may be None here; check it first")
        if t[0] != "rec" or t[1] in self.program.typed_dicts:
            raise fail(node, f"{show_type(t)} has no attribute {node.attr}")
        return {"k": "field", "e": owner, "f": node.attr, "t": self.field_type(t[1], node.attr, node)}

    def on_subscript(self, node: ast.Subscript, env: Env, want: Type | None) -> Expr:
        owner = self.expr(node.value, env)
        t = owner["t"]
        if t[0] == "seq":
            made = self.on_subscript_of(op("unseq", owner), node, env)
            return op("toseq", made) if isinstance(node.slice, ast.Slice) else made
        return self.on_subscript_of(owner, node, env)

    def on_subscript_of(self, owner: Expr, node: ast.Subscript, env: Env) -> Expr:
        t = owner["t"]
        if t[0] == "tuple":
            if isinstance(node.slice, ast.Constant) and isinstance(node.slice.value, int) and 0 <= node.slice.value < len(t) - 1:
                return {"k": "proj", "e": owner, "i": node.slice.value, "t": t[node.slice.value + 1]}
            raise fail(node, "a tuple needs a constant position from 0")
        if t[0] == "rec" and t[1] in self.program.typed_dicts and isinstance(node.slice, ast.Constant):
            return {"k": "field", "e": owner, "f": node.slice.value, "t": self.field_type(t[1], node.slice.value, node)}
        if t[0] == "list":
            if isinstance(node.slice, ast.Slice):
                if node.slice.step is not None:
                    if node.slice.lower is None and node.slice.upper is None and ast.unparse(node.slice.step) == "-1":
                        return op("reverse", owner)
                bounds, step = self.bounds(node.slice, env)
                return op("slice", owner, *bounds) if step == 1 else op("slicestep", owner, *bounds, lit(step))
            return as_number(op("pyget", owner, self.expr(node.slice, env, "int")))
        if t[0] == "dict":
            return op("dictget", owner, self.expr(node.slice, env, t[1]))
        raise fail(node, f"can't index {show_type(t)}")

    def on_joinedstr(self, node: ast.JoinedStr, env: Env, want: Type | None) -> Expr:
        parts: list[Expr] = []
        for piece in node.values:
            if isinstance(piece, ast.Constant):
                parts.append(lit(piece.value))
                continue
            assert isinstance(piece, ast.FormattedValue)
            if piece.conversion != -1:
                raise fail(node, "!r, !s and !a are not supported")
            value = self.expr(piece.value, env)
            spec = "" if piece.format_spec is None else "".join(
                p.value if isinstance(p, ast.Constant) else "?" for p in piece.format_spec.values  # type: ignore[attr-defined]
            )
            parts.append(self.text(value, spec, node))
        if not parts:
            return lit("")
        result = parts[-1]
        for part in reversed(parts[:-1]):
            result = op("concat", part, result)
        return result

    def text(self, value: Expr, spec: str, node: ast.AST) -> Expr:
        if value["t"] == "str" and spec == "":
            return value
        if value["t"] == "int" and spec == "":
            return op("intstr", value)
        if value["t"] == "float" and "?" not in spec:
            return {"k": "fmt", "n": f"py:{spec}", "as": [value], "t": "str"}
        raise fail(node, f"can't format {show_type(value['t'])} with {spec!r}")

    # Comprehensions.

    def iterable(self, node: ast.expr, env: Env, want: Type | None = None) -> Expr:
        if isinstance(node, ast.Call) and not self.program.externs.find(node):
            f = node.func
            name = f.id if isinstance(f, ast.Name) else None
            if name == "range" and not node.keywords and self.program.find(self.key, name) is None:
                args = [self.expr(a, env, "int") for a in node.args]
                if len(args) == 1:
                    return op("range", lit(0), args[0])
                return op("range", *args) if len(args) == 2 else op("rangestep", *args)
            if name == "enumerate" and len(node.args) == 1 and not node.keywords:
                return op("enum", self.iterable(node.args[0], env))
            start = node.args[1:] or [k.value for k in node.keywords if k.arg == "start"]
            if name == "enumerate" and len(node.args) + len(node.keywords) == 2 and len(start) == 1:
                first = self.expr(start[0], env, "int")
                if first["k"] in ("lit", "var"):
                    pairs = op("enum", self.iterable(node.args[0], env))
                    pair = var(self.fresh("pair"), pairs["t"][1])
                    number = op("iadd", first, {"k": "proj", "e": pair, "i": 0, "t": "int"})
                    body = {"k": "tup", "es": [number, {"k": "proj", "e": pair, "i": 1, "t": pair["t"][2]}], "t": pair["t"]}
                    return {"k": "map", "x": pair["n"], "src": pairs, "body": body, "t": pairs["t"]}
            if name == "zip" and len(node.args) == 2:
                strict = [k.value for k in node.keywords if k.arg == "strict"]
                if strict and not (isinstance(strict[0], ast.Constant) and strict[0].value is False):
                    raise fail(node, "zip(strict=True) is not supported")
                return op("zip", *(self.iterable(a, env) for a in node.args))
            if name == "reversed" and len(node.args) == 1:
                return op("reverse", self.iterable(node.args[0], env))
            if isinstance(f, ast.Attribute) and f.attr in ("items", "keys", "values") and not node.args:
                owner = self.expr(f.value, env)
                if owner["t"][0] == "dict":
                    return op("dict" + f.attr, owner)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "map" and len(node.args) == 2 and "map" not in env.types:
            name = self.fresh("x").replace("'", "_")
            each = ast.Call(node.args[0], [ast.Name(name, ast.Load())], [])
            made = ast.ListComp(each, [ast.comprehension(ast.Name(name, ast.Store()), node.args[1], [], 0)])
            return self.expr(ast.fix_missing_locations(ast.copy_location(made, node)), env, want)
        value = plain_list(self.expr(node, env, None if self.kind(node, env) in (BYTES, BYTEARRAY) else want) if want == ["list", "int"] else self.expr(node, env, want))
        if value["t"][0] == "dict":
            return op("dictkeys", value)
        if value["t"][0] == "tuple" and len(set(map(str, value["t"][1:]))) == 1:
            parts = [{"k": "proj", "e": value, "i": i, "t": t} for i, t in enumerate(value["t"][1:])]
            return {"k": "list", "es": parts, "t": ["list", value["t"][1]]}
        if value["t"][0] != "list":
            raise fail(node, f"can't loop over {show_type(value['t'])}")
        if value["t"] == BYTEARRAY:  # Python gives whole numbers when it goes through bytes
            name = self.fresh("b")
            return {"k": "map", "x": name, "src": value, "body": as_number(var(name, "u8")), "t": ["list", "int"]}
        return value

    def comprehension(self, element: ast.expr, generators: list[ast.comprehension], env: Env, want: Type | None) -> Expr:
        first, *rest = generators
        if first.is_async:
            raise fail(element, "async is not supported")
        source = self.iterable(first.iter, env)
        name, inner, unpack = self.binder(first.target, source["t"][1], env)
        for test in first.ifs:
            condition = self.condition(test, inner)
            if self.tests_option(test, inner):
                raise fail(test, "move this None check into a for loop")
            source = {"k": "filter", "x": name, "src": source, "body": unpack(condition), "t": source["t"]}
        if rest:
            body = self.comprehension(element, rest, inner, want)
            return {"k": "flat", "x": name, "src": source, "body": unpack(body), "t": body["t"]}
        body = self.keep(element, inner, want)
        return {"k": "map", "x": name, "src": source, "body": unpack(body), "t": ["list", body["t"]]}

    def binder(self, target: ast.expr, type_: Type, env: Env) -> tuple[str, Env, Any]:
        if isinstance(target, ast.Name):
            return target.id, env.bind(target.id, type_), lambda body: body
        name = self.fresh("item")
        made, inner = self.assign(target, var(name, type_), env.bind(name, type_))

        def unpack(body: Expr) -> Expr:
            for statement in reversed(made):
                body = {"k": "let", "n": statement["n"], "e": statement["e"], "b": body, "t": body["t"]}
            return body

        return name, inner, unpack

    def on_listcomp(self, node: ast.ListComp, env: Env, want: Type | None) -> Expr:
        item = want[1] if isinstance(want, list) and want[0] == "list" else None
        return self.comprehension(node.elt, node.generators, env, item)

    def on_generatorexp(self, node: ast.GeneratorExp, env: Env, want: Type | None) -> Expr:
        return self.comprehension(node.elt, node.generators, env, want)

    def on_dictcomp(self, node: ast.DictComp, env: Env, want: Type | None) -> Expr:
        pair = ast.copy_location(ast.Tuple([node.key, node.value], ast.Load()), node)
        wanted = ["tuple", want[1], want[2]] if isinstance(want, list) and want[0] == "dict" else None
        pairs = self.comprehension(pair, node.generators, env, wanted)
        key, value = pairs["t"][1][1:]
        if not key_type(key):
            raise fail(node, "dictionary keys must be int, str, bool or a tuple of those")
        return {"k": "todict", "e": pairs, "t": ["dict", key, value]}

    # Calls.

    def on_call(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        f = node.func
        if isinstance(f, ast.Name) and f.id in env.types:
            if env.types[f.id] == "ZZ" and len(node.args) == 1 and not node.keywords:
                return self.expr(node.args[0], env, "int")
            raise fail(node, "a function kept in a variable can't be called")
        if isinstance(f, ast.Name):
            key = self.program.find(self.key, f.id)
            if key is not None:
                return self.user_call(key, node, env)
            if self.program.constant(self.key, f.id) == INTEGERS and len(node.args) == 1 and not node.keywords:
                return self.expr(node.args[0], env, "int")
            if f.id in self.program.structs:
                return self.construct(f.id, node, env)
            method = getattr(self, f"call_{f.id}", None)
            if method is not None:
                return method(node, env, want)
        if isinstance(f, ast.Attribute):
            if f.attr == "join" and len(node.args) == 1 and not node.keywords and self.peek(f.value, env) in (BYTES, BYTEARRAY):
                return self.join_bytes(f.value, node, env)
            if f.attr == "translate" and len(node.args) == 1 and not node.keywords and self.peek(f.value, env) in (BYTES, BYTEARRAY):
                data, table = self.expr(f.value, env), self.expr(node.args[0], env)
                if table["t"] not in (BYTES, BYTEARRAY):
                    raise fail(node, "the table must be bytes")
                made = op("translate", plain_list(data), plain_list(table))
                return op("toseq", made) if data["t"] == BYTES else made
            if f.attr == "join" and len(node.args) == 1 and not node.keywords:
                return op("join", self.expr(f.value, env, "str"), self.iterable(node.args[0], env))
            owner = self.expr(f.value, env)
            if owner["t"] == "ZZ" and f.attr in RING_CALLS and not node.keywords:
                return self.ring_call(f.attr, node, env)
            if owner["t"][0] == "dict" and f.attr == "get" and not node.keywords:
                found = op("dictget?", owner, self.expr(node.args[0], env, owner["t"][1]))
                if len(node.args) == 1:
                    return found
                name = self.fresh("got")
                value_type = owner["t"][2]
                default = self.expr(node.args[1], env, value_type)
                return {"k": "match", "e": found, "v": name, "some": var(name, value_type), "none": default, "t": value_type}
            if owner["t"][0] == "list" and f.attr == "copy" and not node.args:
                return owner
        raise fail(node, "this call is not supported; use a function from this file or a listed outside function")

    def user_call(self, name: str, node: ast.Call, env: Env) -> Expr:
        name = self.program.instance(name, lambda: self.given_types(name, node, env))
        self.program.called[(self.key, ast.unparse(node))] = name
        if name == self.key:
            if self.ret == UNKNOWN:
                raise fail(node, "a function that calls itself needs a return type")
            target = {"params": self.params, "ret": self.ret}
        else:
            target = self.visit(name)
        names = [n for n, _ in target["params"]]
        given = [*zip(names, node.args, strict=False), *((k.arg, k.value) for k in node.keywords)]
        if len(node.args) > len(names) or any(isinstance(a, ast.Starred) for a in node.args) or [n for n, _ in given] != [n for n in names if n in dict(given)]:
            raise fail(node, "call this function with plain arguments in the order of its parameters")
        spec = self.program.functions[name].args
        defaults = dict(zip([p.arg for p in spec.args[len(spec.args) - len(spec.defaults) :]], spec.defaults, strict=True))
        if any(n not in dict(given) and n not in defaults for n in names):
            raise fail(node, "this call leaves out a parameter that has no default")
        args = [self.expr(dict(given).get(n, defaults.get(n)), env, t) for n, t in target["params"]]
        return {"k": "call", "n": name, "as": args, "t": target["ret"]}

    def given_types(self, name: str, node: ast.Call, env: Env) -> list[list[Any]]:
        """The types this call passes, for a function that is used with several."""
        spec = self.program.functions[name].args
        defaults = dict(zip([p.arg for p in spec.args[len(spec.args) - len(spec.defaults) :]], spec.defaults, strict=True))
        given = {**dict(zip([p.arg for p in spec.args], node.args, strict=False)), **{k.arg: k.value for k in node.keywords}}
        if any(p.arg not in given and p.arg not in defaults for p in spec.args):
            raise fail(node, "this call leaves out a parameter that has no default")
        return [[p.arg, self.expr(given.get(p.arg, defaults.get(p.arg)), env)["t"]] for p in spec.args]

    def ring_call(self, name: str, node: ast.Call, env: Env) -> Expr:
        """A method of SymPy's ring of integers, by what it does to plain integers."""
        if name == "sum":
            return self.call_sum(ast.copy_location(ast.Call(ast.Name("sum", ast.Load()), node.args, []), node), env, "int")
        pattern = ast.parse(RING_CALLS[name].replace("$", "__arg"), mode="eval").body
        count = len({n.id for n in ast.walk(pattern) if isinstance(n, ast.Name) and n.id.startswith("__arg")})
        if len(node.args) != count:
            raise fail(node, "this method takes other arguments")
        inner, binds = env, []
        for i, arg in enumerate(node.args, 1):
            value = self.expr(arg, env, "int")
            binds.append((f"__arg{i}", self.fresh("arg"), value))
            inner = inner.bind(f"__arg{i}", "int")
        body = self.expr(ast.fix_missing_locations(ast.copy_location(pattern, node)), inner)
        return substitute(body, {n: v for n, _, v in binds}) if all(v["k"] in ("var", "lit") for *_, v in binds) else self.let_all(binds, body)

    @staticmethod
    def let_all(binds: list[tuple[str, str, Expr]], body: Expr) -> Expr:
        body = substitute(body, {n: var(fresh, v["t"]) for n, fresh, v in binds})
        for _, fresh, value in reversed(binds):
            body = {"k": "let", "n": fresh, "e": value, "b": body, "t": body["t"]}
        return body

    def construct(self, name: str, node: ast.Call, env: Env) -> Expr:
        fields = self.program.structs[name]
        given: dict[str, ast.expr] = {f: a for (f, _, _), a in zip(fields, node.args, strict=False)}
        for keyword in node.keywords:
            if keyword.arg is None or keyword.arg in given:
                raise fail(node, "** and repeated fields are not supported")
            given[keyword.arg] = keyword.value
        values = {}
        types = {f: t for f, t, _ in fields}
        for field, value in given.items():
            if field not in types:
                raise fail(node, f"{name} has no field {field}")
            values[field] = self.keep(value, env, types[field])
        for field, type_, default in fields:
            if field not in values:
                if default is None:
                    raise fail(node, f"missing field {field}")
                values[field] = self.expr(default, env, type_)
        return {"k": "rec", "r": name, "fs": values, "t": ["rec", name]}

    def join_bytes(self, between: ast.expr, node: ast.Call, env: Env) -> Expr:
        """b"".join(parts)"""
        if not isinstance(between, ast.Constant) or between.value:
            raise fail(node, 'bytes can be joined with b"" only')
        parts = self.iterable(node.args[0], env)
        if parts["t"] not in (["list", BYTES], ["list", BYTEARRAY]):
            raise fail(node, "join works on bytes here")
        if parts["k"] == "map":  # the same as making the list first
            return op("toseq", {**parts, "k": "flat", "body": plain_list(parts["body"]), "t": BYTEARRAY})
        name = self.fresh("part")
        return op("toseq", {"k": "flat", "x": name, "src": parts, "body": plain_list(var(name, parts["t"][1])), "t": BYTEARRAY})

    def call_bytearray(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        if not node.args and not node.keywords:
            return {"k": "list", "es": [], "t": BYTEARRAY}
        arg = self.one(node)
        if self.kind(arg, env) == "int":
            return op("filled", self.expr(arg, env), {**lit(0), "t": "u8"})
        return self.octets(arg, env)

    def call_bytes(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        return op("toseq", self.call_bytearray(node, env, None))

    def one(self, node: ast.Call) -> ast.expr:
        if len(node.args) != 1 or node.keywords:
            raise fail(node, "this built-in is supported with one plain argument")
        return node.args[0]

    def call_len(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        value = plain_list(self.expr(self.one(node), env))
        if value["t"] == "str":
            return op("strlen", value)
        return op("dictlen" if value["t"][0] == "dict" else "len", value)

    def call_int(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        value = self.expr(self.one(node), env)
        if value["t"] == "int":
            return value
        if value["t"] == "bool":
            return {"k": "if", "c": value, "a": lit(1), "b": lit(0), "t": "int"}
        if value["t"] == "float":
            return {"k": "toint", "n": "int", "as": [value], "t": "int"}
        raise fail(node, "int() is supported on numbers only")

    def call_float(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        return self.expr(self.one(node), env, "float")

    def call_str(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        return self.text(self.expr(self.one(node), env), "", node)

    def call_abs(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        value = self.expr(self.one(node), env)
        return op("iabs" if value["t"] == "int" else "fabs", value)

    def call_round(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        value = self.expr(node.args[0], env)
        if len(node.args) == 1:
            return value if value["t"] == "int" else {"k": "toint", "n": "round", "as": [self.coerce(value, "float", node)], "t": "int"}
        return op("fround", self.coerce(value, "float", node), self.expr(node.args[1], env, "int"))

    def call_list(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        if not node.args and isinstance(want, list) and want[0] == "list":
            return {"k": "list", "es": [], "t": want}
        return self.iterable(self.one(node), env, want)

    def call_sorted(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        reverse = [k.value for k in node.keywords if k.arg == "reverse"]
        if len(reverse) == len(node.keywords) == 1 and isinstance(reverse[0], ast.Constant) and len(node.args) == 1:
            # Python keeps equal items in order. Equal whole numbers and texts can't be told apart, so turning the list around is the same.
            made = self.call_sorted(ast.copy_location(ast.Call(node.func, node.args, []), node), env, want)
            if made["t"] == ["list", "float"]:
                raise fail(node, "sorted with reverse is supported on int and str")
            return op("reverse", made) if reverse[0].value else made
        value = self.iterable(self.one(node), env)
        if value["t"] == ["list", "str"]:
            return op("sortedstr", value)
        if value["t"] == ["list", "int"]:
            return op("sortedints", value)
        if value["t"] == ["list", "float"]:
            return op("fsorted", value)
        raise fail(node, "sorted is supported on lists of int, str or float")

    def call_sum(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        if len(node.args) == 2 and not node.keywords:
            total = self.iterable(node.args[0], env)
            if total["t"] == ["list", "int"]:
                start = self.expr(node.args[1], env, "int")
                if start["k"] in ("lit", "var"):
                    return op("iadd", start, op("isum", total))
            raise fail(node, "sum with a start is supported on int")
        value = self.iterable(self.one(node), env)
        if value["t"] == ["list", "int"]:
            return op("isum", value)
        if value["t"] == ["list", "float"]:
            return op("fsum", value)
        raise fail(node, "sum is supported on int or float")

    def call_tuple(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        item = want[1] if isinstance(want, list) and want[0] == "seq" else None
        if not node.args and item is not None:
            return op("toseq", {"k": "list", "es": [], "t": ["list", item]})
        return op("toseq", self.iterable(self.one(node), env, ["list", item] if item is not None and not isinstance(node.args[0], ast.Name | ast.Call) else None))

    def quantifier(self, node: ast.Call, env: Env, which: str) -> Expr:
        arg = self.one(node)
        if isinstance(arg, ast.GeneratorExp) and len(arg.generators) == 1:
            generator = arg.generators[0]
            source = self.iterable(generator.iter, env)
            name, inner, unpack = self.binder(generator.target, source["t"][1], env)
            for test in generator.ifs:
                condition = self.condition(test, inner)
                if can_fail(condition):
                    raise fail(test, "this filter can fail; use a for loop")
                source = {"k": "filter", "x": name, "src": source, "body": unpack(condition), "t": source["t"]}
            return {"k": which, "x": name, "src": source, "body": unpack(self.condition(arg.elt, inner)), "t": "bool"}
        source = self.iterable(arg, env)
        name = self.fresh("item")
        truth = self.truth(var(name, source["t"][1]), node)
        return {"k": which, "x": name, "src": source, "body": lit(True) if truth is None else truth, "t": "bool"}

    def call_any(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        return self.quantifier(node, env, "any")

    def call_all(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        return self.quantifier(node, env, "all")

    def call_bool(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        return self.condition(self.one(node), env)

    def call_divmod(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        if len(node.args) != 2 or node.keywords:
            raise fail(node, "divmod takes two numbers")
        binds = [(f"__arg{i}", self.fresh("arg"), self.expr(a, env, "int")) for i, a in enumerate(node.args, 1)]
        a, b = (var(n, "int") for n, _, _ in binds)
        body = {"k": "tup", "es": [op("ifloordiv", a, b), op("imod", a, b)], "t": ["tuple", "int", "int"]}
        return self.let_all(binds, body)

    def extreme(self, node: ast.Call, env: Env, which: str) -> Expr:
        if node.keywords:
            raise fail(node, f"{which} is supported without key or default")
        if len(node.args) == 1:
            value = self.iterable(node.args[0], env)
            if value["t"] == ["list", "int"]:
                return op(f"{which}ints", value)
            raise fail(node, f"{which} of one list is supported for int only")
        result = self.expr(node.args[0], env)
        for arg in node.args[1:]:
            a, b, kind = self.numbers(result, self.expr(arg, env), node)
            result = op(("i" if kind == "int" else "pyf") + which, a, b)
        return result

    def call_max(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        return self.extreme(node, env, "max")

    def call_min(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        return self.extreme(node, env, "min")


def as_number(value: Expr) -> Expr:
    """An item read from bytes is a whole number in Python."""
    return {"k": "conv", "e": value, "t": "int"} if value["t"] == "u8" else value


def failures(value: Expr) -> set[str]:
    """The ways in which working this out can fail. Outside functions and calls count as two, because nobody knows."""
    found: set[str] = set()
    for n in walk(value):
        kind = n.get("k")
        if kind in ("call", "ext", "toint", "fnr"):
            found |= {"some", "others"}
        elif kind == "fail":
            found.add(n["kind"])
        elif kind in ("modify", "idx", "idxmodify") or (kind == "op" and n["op"] in ("pyget", "poplast", "popfirst")):
            found.add("index")
        elif kind == "dictmodify" or (kind == "op" and n["op"] == "dictget"):
            found.add("key")
        elif kind == "op" and n["op"] in ("ifloordiv", "imod", "itruediv", "pydiv"):
            if n["as"][1]["k"] != "lit" or not n["as"][1]["v"]:
                found.add("zeroDiv")
        elif kind == "op" and OPS[n["op"]][2]:
            found.add("value")
    return found


def first_named(test: ast.expr) -> ast.NamedExpr | None:
    """The `(n := ...)` that a test works out before anything else."""
    while not isinstance(test, ast.NamedExpr):
        if isinstance(test, ast.Compare):
            test = test.left
        elif isinstance(test, ast.UnaryOp):
            test = test.operand
        elif isinstance(test, ast.BoolOp):
            test = test.values[0]
        else:
            return None
    return test


def replaced(node: ast.If, named: ast.NamedExpr) -> ast.If:
    """The same `if` with the name in place of `(name := ...)`. The two bodies stay the very same nodes."""

    def swap(test: ast.expr) -> ast.expr:
        if test is named:
            return ast.copy_location(ast.Name(named.target.id, ast.Load()), named)
        made = copy.copy(test)
        if isinstance(made, ast.Compare):
            made.left = swap(made.left)
        elif isinstance(made, ast.UnaryOp):
            made.operand = swap(made.operand)
        elif isinstance(made, ast.BoolOp):
            made.values = [swap(made.values[0]), *made.values[1:]]
        return made

    return ast.copy_location(ast.If(swap(node.test), node.body, node.orelse), node)


def key_type(t: Type) -> bool:
    """Whether Python can use such a value as a dictionary key, and Lean can compare it."""
    if isinstance(t, str):
        return t in ("int", "str", "bool")
    return t[0] in ("tuple", "seq") and all(key_type(part) for part in t[1:])


def fold(condition: Expr) -> bool | None:
    """The value of a condition made of fixed parts, or None."""
    if condition["k"] == "lit":
        return bool(condition["v"])
    if condition["k"] == "op" and condition["op"] in ("not", "and", "or"):
        parts = [fold(a) for a in condition["as"]]
        if condition["op"] == "not":
            return None if parts[0] is None else not parts[0]
        if parts[0] is (condition["op"] == "or"):
            return parts[0]
        return parts[1] if parts[0] is not None else None
    return None


def is_pop(node: ast.expr) -> bool:
    first = isinstance(node, ast.Call) and len(node.args) == 1 and isinstance(node.args[0], ast.Constant) and node.args[0].value == 0
    return isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "pop" and (not node.args or first) and not node.keywords


def own_breaks(body: list[ast.stmt]) -> bool:
    """Whether a loop with this body has a break of its own."""
    for s in body:
        if isinstance(s, ast.Break):
            return True
        if isinstance(s, ast.If) and (own_breaks(s.body) or own_breaks(s.orelse)):
            return True
        if isinstance(s, ast.For | ast.While) and own_breaks(s.orelse):
            return True
    return False


def empty_list(node: ast.expr) -> bool:
    return isinstance(node, ast.List | ast.Tuple) and not node.elts


def plain_list(value: Expr) -> Expr:
    """A tuple of any length as a list."""
    if value["t"][0] != "seq":
        return value
    return value["as"][0] if value["k"] == "op" and value["op"] == "toseq" else op("unseq", value)


def right_items(value: Expr) -> Expr | None:
    """The items of a list, of a tuple of any length, or of a fixed tuple with items of one type."""
    t = value["t"]
    if t[0] in ("list", "seq"):
        return plain_list(value)
    if len(set(map(str, t[1:]))) == 1:
        return {"k": "list", "es": [{"k": "proj", "e": value, "i": i, "t": p} for i, p in enumerate(t[1:])], "t": ["list", t[1]]}
    return None


def can_fail(value: Expr) -> bool:
    """Whether working this out might raise. Calls count, to be on the safe side."""
    return any(n.get("k") in ("call", "ext", "toint", "fnr", "fail", "modify", "dictmodify") or (n.get("k") == "op" and OPS[n["op"]][2]) for n in walk(value))


def substitute(value: Any, names: dict[str, Expr]) -> Any:
    if isinstance(value, dict):
        if value.get("k") == "var" and value["n"] in names:
            return names[value["n"]]
        return {k: substitute(v, names) for k, v in value.items()}
    return [substitute(v, names) for v in value] if isinstance(value, list) else value


def _float(value: Expr) -> float:
    from ..ir import bits_float

    return bits_float(value["v"])


def join_types(types: list[Type], node: ast.AST) -> Type:
    """The type both sides of a conditional fit into."""
    result: Type = None
    for t in types:
        if result is None or result == t:
            result = t
        elif {str(result), str(t)} == {"int", "float"}:
            result = "float"
        elif t == ["opt", "?"]:
            result = result if isinstance(result, list) and result[0] == "opt" else ["opt", result]
        elif result == ["opt", "?"]:
            result = t if isinstance(t, list) and t[0] == "opt" else ["opt", t]
        elif isinstance(result, list) and result[0] == "opt" and result[1] == t:
            continue
        elif isinstance(t, list) and t[0] == "opt" and t[1] == result:
            result = t
        else:
            raise fail(node, f"the two sides have different types: {show_type(result)} and {show_type(t)}")
    return result


# Aliasing. The shared form has values, not references, so a list or dictionary that is changed in
# place must not be reachable in a second way while it is still being changed.


def root_name(node: ast.expr) -> str | None:
    while isinstance(node, ast.Subscript | ast.Attribute):
        node = node.value
    return node.id if isinstance(node, ast.Name) else None


def mutations(node: ast.AST, lists: set[str] | None = None) -> list[ast.expr]:
    """The containers changed in place inside a node, as the expression that names each. `lists` names the variables for which
    `x += ...` changes a list."""
    found: list[ast.expr] = []
    for n in ast.walk(node):
        targets: list[ast.expr] = []
        if isinstance(n, ast.Assign):
            targets = n.targets
        elif isinstance(n, ast.AugAssign | ast.AnnAssign):
            targets = [n.target]
        found += [t for target in targets for t in (target.elts if isinstance(target, ast.Tuple | ast.List) else [target]) if isinstance(t, ast.Subscript | ast.Attribute)]
        if isinstance(n, ast.AugAssign) and isinstance(n.op, ast.Add) and isinstance(n.target, ast.Name) and lists is not None and n.target.id in lists:
            found.append(n.target)
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr in CHANGES:
            owner = n.func.value
            if isinstance(owner, ast.Call) and isinstance(owner.func, ast.Attribute):
                owner = ast.Subscript(owner.func.value, ast.Constant(0), ast.Load())
            found.append(owner)
    return found


def simple_statements(node: ast.AST) -> list[ast.stmt]:
    return [s for s in ast.walk(node) if isinstance(s, ast.stmt) and not hasattr(s, "body")]


def assigned_names(node: ast.stmt) -> set[str]:
    targets = node.targets if isinstance(node, ast.Assign) else [node.target] if isinstance(node, ast.AnnAssign) else []
    return {n.id for t in targets for n in ast.walk(t) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}


class Aliasing:
    """Collects every value a function stores, with its type, then rejects unsafe sharing."""

    def __init__(self, program: Program, function: ast.FunctionDef, key: str) -> None:
        self.program = program
        self.function = function
        self.key = key
        self.stored: dict[int, tuple[ast.expr, Type]] = {}
        self.assigned: dict[int, tuple[set[str], ast.expr, Type]] = {}
        self.lists: set[str] = set()
        self.chained: list[tuple[set[str], Type]] = []

    def changes(self, node: ast.AST) -> list[ast.expr]:
        return mutations(node, self.lists)

    def mutable(self, t: Type) -> bool:
        if isinstance(t, str):
            return False
        if t[0] in ("list", "dict"):
            return True
        if t[0] == "rec":
            return t[1] in self.program.typed_dicts or any(self.mutable(f) for _, f, _ in self.program.structs[t[1]])
        return any(self.mutable(part) for part in t[1:])

    def fresh(self, node: ast.expr, t: Type) -> bool:
        """Whether the expression makes a value nothing else can reach. Parts are checked on their own."""
        if isinstance(node, ast.List | ast.Dict | ast.Tuple | ast.ListComp | ast.DictComp):
            return True
        if isinstance(node, ast.IfExp):
            return self.fresh(node.body, t) and self.fresh(node.orelse, t)
        found = self.program.externs.find(node)
        if found is not None:
            return bool(found[0].get("fresh", True))
        shallow = isinstance(node, ast.BinOp) or (isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Slice))
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in self.program.structs:
                return True
            called = self.program.called.get((self.key, ast.unparse(node)))
            if called in self.program.ready:
                shallow = not Origins(self.program, {"fns": list(self.program.ready.values())}).function(called)
                return shallow and not any(self.mutable(part) for part in t[1:] if t[0] in ("list", "dict"))
            shallow = (isinstance(node.func, ast.Name) and node.func.id in FRESH_CALLS) or (
                isinstance(node.func, ast.Attribute) and node.func.attr == "copy"
            )
        return shallow and not any(self.mutable(part) for part in t[1:] if t[0] in ("list", "dict"))

    def check(self) -> None:
        function = self.function
        changed = self.changes(function)
        if not changed:
            return
        roots = {root_name(c) for c in changed}
        if None in roots:
            raise fail(None, f"{function.name}: change a list or dictionary through its variable")
        for name in sorted(str(r) for r in roots & {a.arg for a in function.args.args} if not self.own_copy(str(r))):
            raise Unsupported(f"{function.name}: parameter {name} is changed in place; copy it first")
        for n in ast.walk(function):
            if isinstance(n, ast.For | ast.comprehension):
                names = {x.id for x in ast.walk(n.target) if isinstance(x, ast.Name)}
                if names & roots:
                    raise Unsupported(f"{function.name}: loop variable {sorted(names & roots)[0]} is changed in place; build a new value instead")
            if isinstance(n, ast.For):
                read = {x.id for x in ast.walk(n.iter) if isinstance(x, ast.Name)}
                touched = {root_name(c) for s in n.body for c in self.changes(s)}
                if read & touched:
                    raise Unsupported(f"{function.name}: {sorted(str(x) for x in read & touched)[0]} is changed while the loop reads it")
        for names, t in self.chained:
            if self.mutable(t) and names & roots:
                raise Unsupported(f"{function.name}: {' and '.join(sorted(names))} are one list or dictionary that is changed in place; copy it")
        # Where only whole items are replaced, as in rows[i] = new, it doesn't matter that items are shared.
        slots = {id(t) for n in ast.walk(function) if isinstance(n, ast.Assign) for target in n.targets for t in ast.walk(target) if isinstance(t, ast.Subscript)}
        flat = {r for r in roots if all(isinstance(c, ast.Name) or (id(c) in slots and isinstance(c, ast.Subscript) and isinstance(c.value, ast.Name)) for c in changed if root_name(c) == r)}
        for targets, value, t in self.assigned.values():
            if targets & roots <= flat and self.copies_top(value) and self.finished(value, (self.reads(value) & roots) - targets):
                continue
            if self.mutable(t) and not self.fresh(value, t) and (targets & roots or not self.finished(value, self.reads(value) & roots)):
                raise fail(value, "this gives a second name to a list or dictionary that is changed in place; use list(...) or go through the full path")
        nested = any(isinstance(c, ast.Subscript | ast.Attribute) and isinstance(c.value, ast.Subscript | ast.Attribute) for c in changed) or any(
            isinstance(c, ast.Subscript) for c in changed
        )
        last = {id(x) for n in ast.walk(function) if isinstance(n, ast.Return) for x in ast.walk(n)}
        for value, t in self.stored.values():
            if not self.mutable(t) or self.fresh(value, t) or id(value) in last:
                continue  # what a return statement builds can't be changed any more
            if isinstance(value, ast.Name) and value.id in roots:
                if not self.stored_when_done(value.id):
                    raise Unsupported(f"{function.name}: {value.id} is stored and also changed in place; finish changing it, then store it, in the block that creates it")
            elif nested:
                raise fail(value, "a function that changes nested values must store copies, such as list(...)")

    @staticmethod
    def copies_top(node: ast.expr) -> bool:
        """Whether this builds a new outer list, even if its items are shared."""
        return (
            isinstance(node, ast.BinOp | ast.List | ast.ListComp)
            or (isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Slice))
            or (isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("list", "sorted"))
        )

    def own_copy(self, name: str) -> bool:
        """Whether a parameter is replaced by a copy, as in `f = list(f)`, before anything changes it."""
        for s in self.function.body:
            if any(root_name(c) == name for c in self.changes(s)):
                return False
            if isinstance(s, ast.Assign) and len(s.targets) == 1:
                target = s.targets[0]
                pairs = [(target, s.value)]
                if isinstance(target, ast.Tuple) and isinstance(s.value, ast.Tuple) and len(target.elts) == len(s.value.elts):
                    pairs = list(zip(target.elts, s.value.elts, strict=True))
                for t, value in pairs:
                    if isinstance(t, ast.Name) and t.id == name:
                        kind = next((k for _, v, k in self.assigned.values() if v is s.value), None)
                        if kind is not None and value is not s.value:
                            kind = kind[1 + next(i for i, (_, v) in enumerate(pairs) if v is value)]
                        return kind is not None and self.fresh(value, kind)
            elif name in {n.id for n in ast.walk(s) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}:
                return False
        return False

    def finished(self, value: ast.expr, names: set[str | None]) -> bool:
        """Whether every change to these containers comes in an earlier top-level statement."""
        body = self.function.body
        here = next(i for i, s in enumerate(body) if any(x is value for x in ast.walk(s)))
        return not any(root_name(c) in names for s in body[here:] for c in self.changes(s))

    @staticmethod
    def reads(node: ast.expr) -> set[str]:
        return {n.id for n in ast.walk(node) if isinstance(n, ast.Name)}

    def stored_when_done(self, name: str) -> bool:
        """True when the only store comes after the last change, in the block that creates the value."""

        def stores(node: ast.AST) -> int:
            return sum(1 for v, _ in self.stored.values() if isinstance(v, ast.Name) and v.id == name and any(x is v for x in ast.walk(node)))

        def changes(node: ast.AST) -> bool:
            return any(root_name(c) == name for c in self.changes(node))

        for n in ast.walk(self.function):
            for block in (getattr(n, "body", None), getattr(n, "orelse", None)):
                if not isinstance(block, list):
                    continue
                starts = [i for i, s in enumerate(block) if name in assigned_names(s)]
                if len(starts) != 1:
                    continue
                rest = block[starts[0] + 1 :]
                last_change = max((i for i, s in enumerate(rest) if changes(s)), default=-1)
                at = [i for i, s in enumerate(rest) if stores(s)]
                if at and sum(stores(s) for s in rest) == stores(self.function) == 1 and at[0] > last_change:
                    return True
        return False


def load(paths: list[Path], externs: list[dict[str, Any]]) -> Program:
    return Program([p.read_text() for p in paths], externs)


class Origins:
    """Which parameters' own lists or dictionaries the result of a function may contain. It errs on the side of yes."""

    def __init__(self, program: Program, module: dict[str, Any]) -> None:
        self.program = program
        self.kinds = {f["name"]: (f["params"], f["ret"]) for f in module["fns"]}
        self.done: dict[str, set[str]] = {}

    @staticmethod
    def holds(t: Type) -> bool:
        """Whether a value of this type is, or contains, something that can be changed in place."""
        return isinstance(t, list) and (t[0] in ("list", "dict", "rec") or any(Origins.holds(p) for p in t[1:]))

    def function(self, key: str) -> set[str]:
        if key in self.done:
            return self.done[key]
        self.done[key] = set()
        node = self.program.functions[key]
        params, ret = self.kinds[key]
        if not self.holds(ret):
            return set()
        kinds = dict(params)
        while True:
            names: dict[str, set[str]] = {n: {n} for n, t in params if self.holds(t)}
            changed = True
            while changed:
                changed = False
                for target, value in self.bindings(node):
                    for name in {n.id for n in ast.walk(target) if isinstance(n, ast.Name)}:
                        more = self.expression(value, names, key, kinds) - names.get(name, set())
                        if more:
                            names[name] = names.get(name, set()) | more
                            changed = True
            found = {o for n in ast.walk(node) if isinstance(n, ast.Return) and n.value is not None for o in self.expression(n.value, names, key, kinds)}
            if found == self.done[key]:
                return found
            self.done[key] = found  # once more, for functions that call themselves

    @staticmethod
    def bindings(node: ast.AST) -> list[tuple[ast.expr, ast.expr]]:
        found: list[tuple[ast.expr, ast.expr]] = []
        for n in ast.walk(node):
            if isinstance(n, ast.Assign):
                for target in n.targets:
                    if isinstance(target, ast.Tuple) and isinstance(n.value, ast.Tuple) and len(target.elts) == len(n.value.elts):
                        found += list(zip(target.elts, n.value.elts, strict=True))
                    else:
                        found.append((target, n.value))
            elif isinstance(n, ast.AnnAssign | ast.AugAssign) and n.value is not None:
                found.append((n.target, n.value))
            elif isinstance(n, ast.For | ast.comprehension):
                found.append((n.target, ast.Subscript(n.iter, ast.Constant(0), ast.Load())))
            elif isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr in ("append", "insert", "extend", "setdefault"):
                value = n.args[-1] if n.args else ast.Constant(0)
                found.append((n.func.value, ast.Subscript(value, ast.Constant(0), ast.Load()) if n.func.attr == "extend" else value))
        return found

    def expression(self, e: ast.expr, names: dict[str, set[str]], key: str, kinds: dict[str, Type]) -> set[str]:
        def go(x: ast.expr) -> set[str]:
            return self.expression(x, names, key, kinds)

        def inside(x: ast.expr) -> set[str]:
            """Origins of the items of a new list made from x: only items that can be changed themselves count."""
            return {o for o in go(x) if any(self.holds(p) for p in (kinds.get(o) or ["list", "int"])[1:])}

        if isinstance(e, ast.Name):
            return names.get(e.id, set())
        if isinstance(e, ast.Tuple | ast.List):
            return set().union(*(go(x) for x in e.elts))
        if isinstance(e, ast.Dict):
            return set().union(*(go(x) for x in e.values))
        if isinstance(e, ast.IfExp):
            return go(e.body) | go(e.orelse)
        if isinstance(e, ast.BoolOp):
            return set().union(*(go(x) for x in e.values))
        if isinstance(e, ast.Subscript):
            return inside(e.value)
        if isinstance(e, ast.BinOp):
            return inside(e.left) | inside(e.right)
        if isinstance(e, ast.ListComp | ast.GeneratorExp):
            return go(e.elt)
        if isinstance(e, ast.DictComp):
            return go(e.value)
        if isinstance(e, ast.Call):
            called = self.program.called.get((key, ast.unparse(e)))
            if called is not None:
                passed = self.function(called)
                spec = [n for n, _ in self.kinds[called][0]]
                given = {**dict(zip(spec, e.args, strict=False)), **{k.arg: k.value for k in e.keywords}}
                return set().union(*(go(given[n]) for n in passed if n in given))
            return set().union(*(inside(a) for a in [*e.args, *([e.func.value] if isinstance(e.func, ast.Attribute) else [])]), set())
        return set()
