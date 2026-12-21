"""Python to the shared form.

Anything outside the supported subset raises Unsupported with a message that says what to change.
Being strict here is what keeps the proof honest: a wrong translation would prove the wrong thing.
"""

from __future__ import annotations

import ast
import copy
from pathlib import Path
from typing import Any

from ..ir import Expr, Stmt, Type, Unsupported, lit, none, op, show_type, var

COMPARE = {ast.Eq: "eq", ast.NotEq: "ne", ast.Lt: "lt", ast.LtE: "le", ast.Gt: "gt", ast.GtE: "ge"}
ARITH = {ast.Add: "add", ast.Sub: "sub", ast.Mult: "mul"}
FRESH_CALLS = {"list", "sorted", "dict"}
MAX_EXACT = 2**53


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
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            return self.type_of(ast.parse(node.value, mode="eval").body)
        if isinstance(node, ast.Name):
            if node.id in ("int", "float", "bool", "str"):
                return node.id
            if node.id in self.structs:
                return ["rec", node.id]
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
                if key not in ("int", "str", "bool") and not (isinstance(key, list) and key[0] == "tuple" and all(k in ("int", "str", "bool") for k in key[1:])):
                    raise fail(node, "dictionary keys must be int, str, bool or a tuple of those")
                return ["dict", key, self.type_of(parts[1])]
        raise fail(node, "unknown type hint")

    def translate(self, target: str) -> dict[str, Any]:
        """Translate a function and every helper it calls. Helpers come first."""
        done: dict[str, dict[str, Any]] = {}
        order: list[str] = []
        active: list[str] = []

        def visit(name: str) -> dict[str, Any]:
            if name in done:
                return done[name]
            if name in active:
                raise Unsupported(f"{name} calls itself; recursion is not supported yet")
            if name not in self.functions:
                raise Unsupported(f"{name} is not a function in this file, a known outside function or a supported built-in")
            active.append(name)
            result = Function(self, self.functions[name], visit).build()
            active.pop()
            done[name] = result
            order.append(name)
            return result

        visit(target)
        fns = [done[name] for name in order]
        return {
            "lang": "python",
            "target": target,
            "structs": {n: [[f, t] for f, t, _ in fields] for n, fields in self.structs.items()},
            "externs": {s["name"]: {"args": s["args"], "ret": s["ret"], "raises": s["raises"]} for s in self.extern_specs},
            "fns": fns,
        }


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
    def __init__(self, program: Program, node: ast.FunctionDef, visit: Any) -> None:
        self.program = program
        self.node = node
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
        if a.vararg or a.kwarg or a.kwonlyargs or a.posonlyargs or a.defaults:
            raise Unsupported(f"{node.name}: only plain parameters with no defaults are supported")
        params = [[p.arg, self.program.type_of(p.annotation)] for p in a.args]
        self.ret = self.program.type_of(node.returns)
        self.aliasing = Aliasing(self.program, node)
        body = [s for s in node.body if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant))]
        env = Env(dict(params))
        statements, falls = self.block(body, env, in_loop=False)
        if falls is not None:
            raise Unsupported(f"{node.name}: every path must end in return")
        self.aliasing.check()
        return {"name": node.name, "params": params, "ret": self.ret, "body": statements}

    # Statements. block() returns the statements and the scope after them, or None if they never fall through.

    def block(self, body: list[ast.stmt], env: Env, in_loop: bool) -> tuple[list[Stmt], Env | None]:
        out: list[Stmt] = []
        for index, node in enumerate(body):
            if isinstance(node, ast.If):
                made, env2 = self.if_statement(node, env, in_loop)
                out += made
            else:
                made, env2 = self.statement(node, env, in_loop)
                out += made
            if env2 is None:
                if index + 1 < len(body):
                    raise fail(body[index + 1], "this can never run")
                return out, None
            env = env2
        return out, env

    def if_statement(self, node: ast.If, env: Env, in_loop: bool) -> tuple[list[Stmt], Env | None]:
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
                raise fail(node, "return needs a value")
            return [{"s": "ret", "e": self.expr(node.value, env, self.ret)}], None
        if isinstance(node, ast.Continue):
            return [{"s": "cont"}], None
        if isinstance(node, ast.Break):
            return [{"s": "break"}], None
        if isinstance(node, ast.Pass):
            return [], env
        if isinstance(node, ast.AnnAssign) and isinstance(node.target, ast.Name) and node.value is not None:
            type_ = self.program.type_of(node.annotation)
            return self.assign(node.target, self.noted(node, node.value, env, type_), env)
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            target = node.targets[0]
            want = env.types.get(target.id) if isinstance(target, ast.Name) else None
            if isinstance(target, ast.Subscript | ast.Attribute):
                return self.store(target, node.value, env)
            return self.assign(target, self.noted(node, node.value, env, want), env)
        if isinstance(node, ast.AugAssign):
            if isinstance(node.target, ast.Name):
                value = ast.copy_location(ast.BinOp(node.target, node.op, node.value), node)
                if isinstance(env.types.get(node.target.id), list):
                    raise fail(node, "use append or build a new list instead of += on a list")
                return self.assign(node.target, self.expr(value, env, env.types.get(node.target.id)), env)
            value = ast.copy_location(ast.BinOp(copy.deepcopy(node.target), node.op, node.value), node)
            return self.store(node.target, value, env)
        if isinstance(node, ast.For):
            return self.for_loop(node, env), self.after_loop(node, env)
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Call):
            return self.effect(node.value, env)
        raise fail(node, f"{type(node).__name__} statements are not supported")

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

    def after_loop(self, node: ast.For, env: Env) -> Env:
        """Loop variables and names first set inside the loop are out of scope afterwards."""
        changed = {n.id for n in ast.walk(node) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
        changed |= {r for r in map(root_name, mutations(node)) if r}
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

            def grow(old: Expr) -> Expr:
                if old["t"][0] != "list":
                    raise fail(call, "append works on lists only")
                arg = call.args[0]
                added = (
                    {"k": "list", "es": [self.keep(arg, env, old["t"][1])], "t": old["t"]}
                    if f.attr == "append"
                    else self.iterable(arg, env, old["t"])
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
        raise fail(call, "a call on its own line must be append, extend or setdefault")

    def store(self, target: ast.expr, value: ast.expr, env: Env) -> tuple[list[Stmt], Env]:
        """d[k] = v, xs[i] = v and item["field"] = v."""
        if isinstance(target, ast.Subscript):
            holder_type = self.peek(target.value, env)
            if holder_type[0] == "dict":
                root, change = self.path(target.value, env)

                def put(old: Expr) -> Expr:
                    return op("dictset", old, self.expr(target.slice, env, old["t"][1]), self.keep(value, env, old["t"][2]))

                return [{"s": "let", "n": root, "e": change(put)}], env.bind(root, env.types[root])
        root, change = self.path(target, env)
        return [{"s": "let", "n": root, "e": change(lambda old: self.keep(value, env, old["t"]))}], env.bind(root, env.types[root])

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
            return True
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
        if t[0] == "list":
            return op("not", op("ieq", op("len", value), lit(0)))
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
        raise fail(node, "this constant is not supported")

    def on_name(self, node: ast.Name, env: Env, want: Type | None) -> Expr:
        if node.id not in env.types:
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
        raise fail(node, "only `-` and `not` are supported here")

    def on_binop(self, node: ast.BinOp, env: Env, want: Type | None) -> Expr:
        a, b = self.expr(node.left, env), self.expr(node.right, env)
        if isinstance(node.op, ast.Add) and a["t"] == b["t"] == "str":
            return op("concat", a, b)
        if isinstance(node.op, ast.Add) and a["t"] == b["t"] and a["t"][0] == "list":
            return op("append", a, b)
        a, b, kind = self.numbers(a, b, node)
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
        b = self.expr(right, env)
        if isinstance(operator, ast.In | ast.NotIn):
            if b["t"][0] == "dict":
                found = op("dicthas", b, self.expr(left, env, b["t"][1]))
            else:
                raise fail(node, "`in` is supported for dictionaries only")
            return op("not", found) if isinstance(operator, ast.NotIn) else found
        a = self.expr(left, env)
        kind = COMPARE.get(type(operator))
        if kind is None:
            raise fail(node, "this comparison is not supported")
        if a["t"] == b["t"] and a["t"] in ("str", "bool") and kind in ("eq", "ne"):
            same = op("seq" if a["t"] == "str" else "beq", a, b)
            return op("not", same) if kind == "ne" else same
        a, b, number = self.numbers(a, b, node)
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
        parts = [self.keep(e, env, w) for e, w in zip(node.elts, wants, strict=True)]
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
        if t[0] == "opt":
            raise fail(node, f"{ast.unparse(node.value)} may be None here; check it first")
        if t[0] != "rec" or t[1] in self.program.typed_dicts:
            raise fail(node, f"{show_type(t)} has no attribute {node.attr}")
        return {"k": "field", "e": owner, "f": node.attr, "t": self.field_type(t[1], node.attr, node)}

    def on_subscript(self, node: ast.Subscript, env: Env, want: Type | None) -> Expr:
        owner = self.expr(node.value, env)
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
                    raise fail(node, "slices with a step are not supported")
                bounds = [
                    none("int") if b is None else {"k": "some", "e": self.expr(b, env, "int"), "t": ["opt", "int"]}
                    for b in (node.slice.lower, node.slice.upper)
                ]
                return op("slice", owner, *bounds)
            return op("pyget", owner, self.expr(node.slice, env, "int"))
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
            if name == "range" and not node.keywords and name not in self.program.functions:
                args = [self.expr(a, env, "int") for a in node.args]
                if len(args) == 1:
                    return op("range", lit(0), args[0])
                return op("range", *args) if len(args) == 2 else op("rangestep", *args)
            if name == "enumerate" and len(node.args) == 1 and not node.keywords:
                return op("enum", self.iterable(node.args[0], env))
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
        value = self.expr(node, env, want)
        if value["t"][0] == "dict":
            return op("dictkeys", value)
        if value["t"][0] == "tuple" and len(set(map(str, value["t"][1:]))) == 1:
            parts = [{"k": "proj", "e": value, "i": i, "t": t} for i, t in enumerate(value["t"][1:])]
            return {"k": "list", "es": parts, "t": ["list", value["t"][1]]}
        if value["t"][0] != "list":
            raise fail(node, f"can't loop over {show_type(value['t'])}")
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
        if key == "float" or (isinstance(key, list) and key[0] != "tuple"):
            raise fail(node, "dictionary keys must be int, str, bool or a tuple of those")
        return {"k": "todict", "e": pairs, "t": ["dict", key, value]}

    # Calls.

    def on_call(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        f = node.func
        if isinstance(f, ast.Name):
            if f.id in self.program.functions:
                return self.user_call(f.id, node, env)
            if f.id in self.program.structs:
                return self.construct(f.id, node, env)
            method = getattr(self, f"call_{f.id}", None)
            if method is not None:
                return method(node, env, want)
        if isinstance(f, ast.Attribute):
            if f.attr == "join" and len(node.args) == 1 and not node.keywords:
                return op("join", self.expr(f.value, env, "str"), self.iterable(node.args[0], env))
            owner = self.expr(f.value, env)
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
        target = self.visit(name)
        if node.keywords or len(node.args) != len(target["params"]):
            raise fail(node, "call this function with plain positional arguments")
        args = [self.expr(a, env, t) for a, (_, t) in zip(node.args, target["params"], strict=True)]
        return {"k": "call", "n": name, "as": args, "t": target["ret"]}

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

    def one(self, node: ast.Call) -> ast.expr:
        if len(node.args) != 1 or node.keywords:
            raise fail(node, "this built-in is supported with one plain argument")
        return node.args[0]

    def call_len(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        value = self.expr(self.one(node), env)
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
        value = self.iterable(self.one(node), env)
        if value["t"] == ["list", "str"]:
            return op("sortedstr", value)
        if value["t"] == ["list", "float"]:
            return op("fsorted", value)
        raise fail(node, "sorted is supported on lists of str or float")

    def call_sum(self, node: ast.Call, env: Env, want: Type | None) -> Expr:
        value = self.iterable(self.one(node), env)
        if value["t"] == ["list", "int"]:
            return op("isum", value)
        if value["t"] == ["list", "float"]:
            return op("fsum", value)
        raise fail(node, "sum is supported on int or float")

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


def mutations(node: ast.AST) -> list[ast.expr]:
    """The containers changed in place inside a node, as the expression that names each."""
    found: list[ast.expr] = []
    for n in ast.walk(node):
        targets: list[ast.expr] = []
        if isinstance(n, ast.Assign):
            targets = n.targets
        elif isinstance(n, ast.AugAssign | ast.AnnAssign):
            targets = [n.target]
        found += [t for t in targets if isinstance(t, ast.Subscript | ast.Attribute)]
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr in ("append", "extend", "setdefault"):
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

    def __init__(self, program: Program, function: ast.FunctionDef) -> None:
        self.program = program
        self.function = function
        self.stored: dict[int, tuple[ast.expr, Type]] = {}
        self.assigned: dict[int, tuple[set[str], ast.expr, Type]] = {}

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
            shallow = (isinstance(node.func, ast.Name) and node.func.id in FRESH_CALLS) or (
                isinstance(node.func, ast.Attribute) and node.func.attr == "copy"
            )
        return shallow and not any(self.mutable(part) for part in t[1:] if t[0] in ("list", "dict"))

    def check(self) -> None:
        function = self.function
        changed = mutations(function)
        if not changed:
            return
        roots = {root_name(c) for c in changed}
        if None in roots:
            raise fail(None, f"{function.name}: change a list or dictionary through its variable")
        for name in sorted(str(r) for r in roots & {a.arg for a in function.args.args}):
            raise Unsupported(f"{function.name}: parameter {name} is changed in place; copy it first")
        for n in ast.walk(function):
            if isinstance(n, ast.For | ast.comprehension):
                names = {x.id for x in ast.walk(n.target) if isinstance(x, ast.Name)}
                if names & roots:
                    raise Unsupported(f"{function.name}: loop variable {sorted(names & roots)[0]} is changed in place; build a new value instead")
            if isinstance(n, ast.For):
                read = {x.id for x in ast.walk(n.iter) if isinstance(x, ast.Name)}
                touched = {root_name(c) for s in n.body for c in mutations(s)}
                if read & touched:
                    raise Unsupported(f"{function.name}: {sorted(str(x) for x in read & touched)[0]} is changed while the loop reads it")
        for targets, value, t in self.assigned.values():
            if self.mutable(t) and not self.fresh(value, t) and (targets & roots or not self.finished(value, self.reads(value) & roots)):
                raise fail(value, "this gives a second name to a list or dictionary that is changed in place; use list(...) or go through the full path")
        nested = any(isinstance(c, ast.Subscript | ast.Attribute) and isinstance(c.value, ast.Subscript | ast.Attribute) for c in changed) or any(
            isinstance(c, ast.Subscript) for c in changed
        )
        for value, t in self.stored.values():
            if not self.mutable(t) or self.fresh(value, t):
                continue
            if isinstance(value, ast.Name) and value.id in roots:
                if not self.stored_when_done(value.id):
                    raise Unsupported(f"{function.name}: {value.id} is stored and also changed in place; finish changing it, then store it, in the block that creates it")
            elif nested:
                raise fail(value, "a function that changes nested values must store copies, such as list(...)")

    def finished(self, value: ast.expr, names: set[str | None]) -> bool:
        """Whether every change to these containers comes in an earlier top-level statement."""
        body = self.function.body
        here = next(i for i, s in enumerate(body) if any(x is value for x in ast.walk(s)))
        return not any(root_name(c) in names for s in body[here:] for c in mutations(s))

    @staticmethod
    def reads(node: ast.expr) -> set[str]:
        return {n.id for n in ast.walk(node) if isinstance(n, ast.Name)}

    def stored_when_done(self, name: str) -> bool:
        """True when the only store comes after the last change, in the block that creates the value."""

        def stores(node: ast.AST) -> int:
            return sum(1 for v, _ in self.stored.values() if isinstance(v, ast.Name) and v.id == name and any(x is v for x in ast.walk(node)))

        def changes(node: ast.AST) -> bool:
            return any(root_name(c) == name for c in mutations(node))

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
