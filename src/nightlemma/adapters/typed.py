"""C++ and Java to the shared form.

Each language has a front end that reads its compiler's own syntax tree, with every type worked out
by that compiler, and turns it into one small tree (described below). This file turns that tree into
the shared form. What the languages do differently is decided here in plain sight: overflow, bad
positions, division by zero, evaluation order, and whether two names can mean one object.

Expressions ("k", always with a type "t"):
  lit(v)  var(id, name)  null  bin(op, a, b)  cmp(op, a, b)  and(a, b)  or(a, b)  not(e)  neg(e)  inv(e)
  cond(c, a, b)  cast(e)  get(e, i, kind)  field(e, f)  size(e)  new(r, as)  tuple(es)  proj(e, i)
  listof(es, frozen)  fill(n, x)  copy(e)  call(n, as)  math(n, as)
  minmax(op, a, b)  abs(e)  emptymap(ordered)  mapget(m, key)  mapor(m, key, d)  maphas(m, key)
  mapat(m, key, kind)  entries(m)  keys(m)  values(m)  slot(m, key, new)
  some(e)  isnull(e)  unwrap(e, kind)  valueor(e, d)  text(e)  concat(es)  same(a, b)  move(e)
Statements ("s"):
  decl(id, name, t, init, ref)  set(lhs, e, compound)  push(lhs, e)  put(m, key, e)  merge(m, key, e)
  sort(lhs)  refill(lhs, e)  if(c, a, b)  foreach(id, name, t, src, body)  count(id, name, t, from, to, down, body)
  ret(e)  cont  break  block(body)  fail(kind)
"""

from __future__ import annotations

import json
from typing import Any

from ..ir import (
    MACHINE,
    Expr,
    Stmt,
    Type,
    Unsupported,
    lit,
    none,
    op,
    show_type,
    var,
    walk,
    wrap,
)

Node = dict[str, Any]
PATHS = ("var", "get", "field", "slot", "unwrap", "mapat")


def stop(node: Node | None, message: str) -> Unsupported:
    where = f"line {node['line']}: " if node and node.get("line") else ""
    return Unsupported(where + message)


def machine(t: Type) -> bool:
    return isinstance(t, str) and t in MACHINE


def nodes(node: Any):
    """Every expression and statement inside a node, itself included, in source order."""
    if isinstance(node, dict):
        yield node
        for key, value in node.items():
            if key != "t":
                yield from nodes(value)
    elif isinstance(node, list):
        for item in node:
            yield from nodes(item)


def root_of(path: Node) -> Node | None:
    """The variable a path starts from."""
    while path["k"] in PATHS and path["k"] != "var":
        path = path["m"] if path["k"] in ("slot", "mapat") else path["e"]
    return path if path["k"] == "var" else None


class Program:
    def __init__(self, tree: dict[str, Any]) -> None:
        self.lang = tree["lang"]
        self.space = tree.get("space")
        self.structs = tree["structs"]
        self.functions = tree["functions"]
        self.constants = tree.get("constants", {})
        self.longest = "i32" if self.lang == "java" else "u64"

    def mutable(self, t: Type, seen: tuple[str, ...] = ()) -> bool:
        """Whether something inside a value of this type can be changed in place."""
        if isinstance(t, str):
            return False
        if t[0] in ("list", "dict"):
            return True
        if t[0] == "rec":
            return t[1] not in seen and any(self.mutable(f, (*seen, t[1])) for _, f in self.structs[t[1]])
        return any(self.mutable(p, seen) for p in t[1:])

    def maps(self, t: Type) -> bool:
        """Whether a type is, or contains, a map."""
        if isinstance(t, str):
            return False
        return t[0] == "dict" or any(self.maps(p) for p in ([f for _, f in self.structs[t[1]]] if t[0] == "rec" else t[1:]))

    def translate(self, target: str) -> dict[str, Any]:
        done: dict[str, dict[str, Any]] = {}
        active: list[str] = []

        def visit(name: str) -> dict[str, Any]:
            if name in done:
                return done[name]
            if name in active:
                raise Unsupported(f"{name} calls itself; recursion is not supported yet")
            if name not in self.functions:
                raise Unsupported(f"{name} is not a function in these files")
            active.append(name)
            made = Function(self, name, self.functions[name], visit).build()
            active.pop()
            done[name] = made
            return made

        visit(target)
        return {
            "lang": self.lang,
            "target": target,
            "space": self.space,
            "structs": self.structs,
            "externs": {},
            "fns": list(done.values()),
        }


class Place:
    """Where something happens: its order in the text, and the loops around it."""

    def __init__(self, at: int, loops: tuple[int, ...]) -> None:
        self.at = at
        self.loops = loops


class Facts:
    """What a function does to each variable, collected before it is translated."""

    def __init__(self, function: Node) -> None:
        self.count = 0
        self.declared: dict[str, Place] = {p["id"]: Place(0, ()) for p in function["params"]}
        self.params = {p["id"] for p in function["params"]}
        self.loop_vars: set[str] = set()
        self.names: dict[str, str] = {p["id"]: p["name"] for p in function["params"]}
        self.inits: dict[str, list[Node | None]] = {}
        # variable -> places. `changed` is a change inside the value, `assigned` a new value for the variable.
        self.changed: dict[str, list[Place]] = {}
        self.assigned: dict[str, list[Place]] = {}
        # Variables whose own list can get longer or shorter.
        self.resized: set[str] = set()
        self.mentions: dict[str, list[Place]] = {}
        self.nested: set[str] = set()
        # (container variable, value stored in it, place)
        self.stores: list[tuple[str, Node, Place]] = []
        # Values that get a second name: (value, place)
        self.shared: list[tuple[Node, Place]] = []
        self.moves: list[tuple[Node, Place]] = []
        self.refs: dict[str, Node] = {}
        self.block(function["body"], ())

    def place(self, loops: tuple[int, ...]) -> Place:
        self.count += 1
        return Place(self.count, loops)

    def block(self, body: list[Node], loops: tuple[int, ...]) -> None:
        for s in body:
            self.statement(s, loops)

    def read(self, node: Any, loops: tuple[int, ...]) -> Place:
        here = self.place(loops)
        for n in nodes(node):
            if n.get("k") == "var":
                self.mentions.setdefault(n["id"], []).append(here)
            elif n.get("k") == "move":
                self.moves.append((n["e"], here))
            if n.get("k") in ("new", "listof", "tuple", "call", "some"):
                self.shared += [(x, here) for x in n.get("as", n.get("es", [n.get("e")])) if x]
        return here

    def through(self, path: Node) -> Node:
        """A path with C++ references replaced by what they refer to."""
        if path["k"] == "var" and path["id"] in self.refs:
            return self.refs[path["id"]]
        if path["k"] in ("slot", "mapat"):
            return {**path, "m": self.through(path["m"])}
        if path["k"] in PATHS and path["k"] != "var":
            return {**path, "e": self.through(path["e"])}
        return path

    def change(self, path: Node, loops: tuple[int, ...], inside: bool, stored: Node | None = None, grows: bool = True) -> None:
        """`inside` is true when the value at the path is itself changed, as push does, and not replaced."""
        self.read(path, loops)
        path = self.through(path)
        root = root_of(path)
        if root is None:
            raise stop(path, "change a list, map or record through its variable")
        here = self.place(loops)
        if path["k"] == "var" and not inside:
            self.assigned.setdefault(root["id"], []).append(here)
            if stored is not None:
                self.inits.setdefault(root["id"], []).append(stored)
                self.shared.append((stored, here))
            return
        self.changed.setdefault(root["id"], []).append(here)
        if path["k"] == "var" and grows:
            self.resized.add(root["id"])
        outer = path if inside else path["m"] if path["k"] in ("slot", "mapat") else path["e"]
        if outer["k"] != "var":
            self.nested.add(root["id"])
        if stored is not None:
            self.stores.append((root["id"], stored, here))
            self.shared.append((stored, here))

    def statement(self, s: Node, loops: tuple[int, ...]) -> None:
        kind = s["s"]
        if kind == "decl":
            here = self.read(s.get("init"), loops)
            self.declared[s["id"]] = here
            self.names[s["id"]] = s["name"]
            self.inits[s["id"]] = [s.get("init")]
            if s.get("ref") == "mut":
                self.refs[s["id"]] = self.through(s["init"])
            elif s.get("init"):
                self.shared.append((s["init"], here))
        elif kind == "set":
            self.read(s["e"], loops)
            self.change(s["lhs"], loops, False, s["e"])
        elif kind == "push":
            self.read(s["e"], loops)
            self.change(s["lhs"], loops, True, s["e"])
        elif kind in ("put", "merge"):
            self.read([s["key"], s["e"]], loops)
            self.change(s["m"], loops, True, s["e"])
        elif kind in ("sort", "refill"):
            self.read(s.get("e"), loops)
            self.change(s["lhs"], loops, True, s.get("e"), grows=False)
        elif kind == "if":
            self.read(s["c"], loops)
            self.block(s["a"], loops)
            self.block(s["b"], loops)
        elif kind in ("foreach", "count"):
            here = self.read([s.get("src"), s.get("from"), s.get("to")], loops)
            inner = (*loops, here.at)
            self.names[s["id"]] = s["name"]
            self.loop_vars.add(s["id"])
            self.declared[s["id"]] = self.place(inner)
            self.block(s["body"], inner)
        elif kind == "ret":
            before = len(self.shared)
            self.read(s["e"], loops)
            del self.shared[before:]  # nothing runs after a return, so a second name can't matter
        elif kind == "block":
            self.block(s["body"], loops)

    def later(self, name: str, places: list[Place], than: Place) -> bool:
        """Whether one of these can run after `than`, while the variable `name` is still the same one."""
        outside = self.declared[name].loops
        for p in places:
            if p.at > than.at or any(loop in than.loops and loop not in outside for loop in p.loops):
                return True
        return False

    def touched_later(self, name: str, than: Place) -> bool:
        return self.later(name, self.changed.get(name, []) + self.assigned.get(name, []), than)


class Function:
    def __init__(self, program: Program, name: str, node: Node, visit: Any) -> None:
        self.p = program
        self.name = name
        self.node = node
        self.visit = visit
        self.java = program.lang == "java"
        self.count = 0
        self.taken: set[str] = set()
        self.names: dict[str, str] = {}
        self.types: dict[str, Type] = {}
        self.known: dict[str, Expr] = {}  # optional values that a test has shown to be there
        self.ordered: set[str] = set()
        self.facts = Facts(node)

    def fresh(self, hint: str) -> str:
        self.count += 1
        return f"{hint}'{self.count}"

    def bind(self, id_: str, name: str, t: Type) -> str:
        unique, n = name, 1
        while unique in self.taken:
            n += 1
            unique = f"{name}_{n}"
        self.taken.add(unique)
        self.names[id_] = unique
        self.types[id_] = t
        return unique

    def build(self) -> dict[str, Any]:
        params = [[self.bind(p["id"], p["name"], p["t"]), p["t"]] for p in self.node["params"]]
        if not self.java:
            for name, t in [*params, ["the result", self.node["ret"]]]:
                if self.p.maps(t):
                    raise Unsupported(f"{self.name}: a map in {name} is not supported in C++, because its order is not part of the model")
        self.ordered |= {p["id"] for p in self.node["params"]}
        self.check_changes()
        body, falls = self.block(self.node["body"])
        if falls:
            raise Unsupported(f"{self.name}: every path must end in return")
        return {"name": self.name, "params": params, "ret": self.node["ret"], "body": body}

    # Two names for one object

    def check_changes(self) -> None:
        facts = self.facts
        for name in facts.changed:
            shown = facts.names.get(name, name)
            if name in facts.loop_vars:
                raise Unsupported(f"{self.name}: loop variable {shown} is changed in place; build a new value")
            if self.java and name in facts.params:
                raise Unsupported(f"{self.name}: parameter {shown} is changed in place; copy it first")
        for name in facts.assigned:
            if name in facts.loop_vars:
                raise Unsupported(f"{self.name}: loop variable {facts.names[name]} is changed in the loop")
        if self.java:
            self.check_sharing()
        else:
            self.check_references()

    def is_fresh(self, node: Node) -> bool:
        """Whether an expression makes a Java object that nothing else can reach, all the way down."""
        t = node["t"]
        if not self.p.mutable(t):
            return True
        kind = node["k"]
        if kind in ("listof", "new", "tuple"):
            return not node.get("frozen") and all(self.is_fresh(x) for x in node.get("es", node.get("as", [])))
        if kind == "fill":
            return self.is_fresh(node["x"])
        if kind == "cond":
            return self.is_fresh(node["a"]) and self.is_fresh(node["b"])
        if kind == "copy":
            return not self.p.mutable(t[1])
        return kind == "emptymap"

    def check_sharing(self) -> None:
        """Java: an object that is changed must have one name for as long as it changes."""
        facts = self.facts
        for name in facts.changed:
            shown = facts.names[name]
            for init in facts.inits.get(name, []):
                if init is not None and not self.is_fresh(init):
                    raise stop(init, f"{shown} is changed in place, so it must start as a new object, such as new ArrayList<>(...) or .clone()")
        for value, here in facts.shared:
            for part in self.aliases(value):
                root = root_of(part)
                if root is None or not self.p.mutable(part["t"]) or root["id"] not in facts.changed:
                    continue
                if facts.touched_later(root["id"], here):
                    raise stop(value, f"{facts.names[root['id']]} gets a second name here and is changed afterwards; store a copy, or finish changing it first")
        for name, value, here in facts.stores:
            if name not in facts.nested or not self.p.mutable(value["t"]) or self.is_fresh(value):
                continue
            root = root_of(value)
            if value["k"] == "var" and root and not facts.later(root["id"], facts.mentions[root["id"]], here) and all(i is not None and self.is_fresh(i) for i in facts.inits.get(root["id"], [None])):
                continue
            raise stop(value, f"{facts.names[name]} has parts that are changed in place, so what is stored in it must be a new object")
        for name in facts.nested:
            for init in facts.inits.get(name, []):
                if init is not None and not self.is_fresh(init):
                    raise stop(init, f"{facts.names[name]} has parts that are changed in place, so it must start as a new object")

    def aliases(self, value: Node) -> list[Node]:
        """The paths whose object may be the value itself. A call may give back any of its arguments."""
        kind = value["k"]
        if kind == "cond":
            return self.aliases(value["a"]) + self.aliases(value["b"])
        if kind in ("mapget", "mapor"):
            base = {"k": "mapat", "m": value["m"], "t": value["t"][1] if value["t"][0] == "opt" else value["t"]}
            return [base, *(self.aliases(value["d"]) if kind == "mapor" else [])]
        if kind in ("entries", "values", "copy"):
            inner = value.get("m", value.get("e"))
            return [{**p, "t": value["t"]} for p in self.aliases(inner)] if self.p.mutable(value["t"][1]) else []
        if kind == "call":
            return [p for a in value["as"] for p in self.aliases(a)]
        if kind in ("some", "proj"):
            return self.aliases(value["e"])
        return [value] if kind in PATHS else []

    def check_references(self) -> None:
        """C++: values are copied, so only references, iterators and moves need care."""
        facts = self.facts
        for value, here in facts.moves:
            if value["k"] != "var" or value["id"] in facts.refs:
                raise stop(value, "std::move is supported on plain local variables")
            if facts.later(value["id"], facts.mentions[value["id"]], here):
                raise stop(value, f"{value['name']} is used after std::move")

    def check_reference(self, s: Node) -> None:
        """A C++ reference is replaced by what it refers to, so that must stay the same while the reference is in use."""
        facts = self.facts
        here = facts.declared[s["id"]]
        init = s["init"]
        uses = facts.mentions.get(s["id"], [])

        def breaks(places: list[Place]) -> bool:
            """Whether one of these comes after the reference was made and before it is last used."""
            return any(facts.later(s["id"], [p], here) and facts.later(s["id"], uses, p) for p in places)

        def written(name: str) -> list[Place]:
            return facts.changed.get(name, []) + facts.assigned.get(name, [])

        if s["ref"] == "mut":
            root = root_of(init)
            if root is None or root["id"] in facts.refs:
                raise stop(s, "a reference must name a part of a local variable")
            if breaks(facts.mentions[root["id"]]):
                raise stop(s, f"{root['name']} is used while the reference {s['name']} to a part of it is in use")
            for n in nodes(init):
                if n.get("k") == "var" and n["id"] != root["id"] and breaks(written(n["id"])):
                    raise stop(s, f"{n['name']} changes while the reference {s['name']} depends on it")
            return
        source = init["m"] if init["k"] == "mapget" else init
        if source["k"] in PATHS:
            root = root_of(source)
            if root is None:
                raise stop(s, "a reference into a temporary value is not supported; make a copy")
            if root["id"] in facts.refs:
                raise stop(s, "a reference to a part of another reference is not supported; make a copy")
            if breaks(written(root["id"])):
                raise stop(s, f"{root['name']} changes while {s['name']} still refers to it; make a copy")
        else:
            raise stop(s, "this reference is not supported; make a copy")

    # Statements

    def block(self, body: list[Node]) -> tuple[list[Stmt], bool]:
        """The statements, and whether the block can reach its end."""
        out: list[Stmt] = []
        for i, s in enumerate(body):
            made, falls = self.statement(s)
            out += made
            if not falls:
                if i + 1 < len(body):
                    raise stop(body[i + 1], "this can never run")
                return out, False
        return out, True

    def statement(self, s: Node) -> tuple[list[Stmt], bool]:
        return getattr(self, f"s_{s['s']}")(s)

    def s_block(self, s: Node) -> tuple[list[Stmt], bool]:
        return self.block(s["body"])

    def s_fail(self, s: Node) -> tuple[list[Stmt], bool]:
        return [{"s": "ret", "e": {"k": "fail", "kind": s["kind"], "t": self.node["ret"]}}], False

    def s_ret(self, s: Node) -> tuple[list[Stmt], bool]:
        self.order_known(s["e"])
        return [{"s": "ret", "e": self.want(s["e"], self.node["ret"])}], False

    def s_cont(self, s: Node) -> tuple[list[Stmt], bool]:
        return [{"s": "cont"}], False

    def s_break(self, s: Node) -> tuple[list[Stmt], bool]:
        return [{"s": "break"}], False

    def order_known(self, node: Node) -> None:
        """A map that keeps no order must not end up in a result."""
        if not self.p.maps(self.node["ret"]):
            return
        for n in [node, *(x for x in nodes(node) if x.get("k") in ("var", "emptymap"))]:
            if isinstance(n["t"], list) and n["t"][0] == "dict" and ((n["k"] == "var" and n["id"] not in self.ordered) or (n["k"] == "emptymap" and not n.get("ordered"))):
                raise stop(node, "the order of a HashMap is not part of the model; use a LinkedHashMap here")

    def s_decl(self, s: Node) -> tuple[list[Stmt], bool]:
        init = s.get("init")
        t = s["t"]
        if init is None:
            self.bind(s["id"], s["name"], t)
            return [], True
        if s.get("ref"):
            self.check_reference(s)
        if s.get("ref") == "mut":
            self.types[s["id"]] = t
            # Touch the place once: that is when C++ adds a missing map key, or leaves the vector.
            if any(n.get("k") == "slot" for n in nodes(init)):
                return self.change(init, lambda now: now), True
            return [{"s": "let", "n": self.fresh("ref"), "e": self.expr(init)}], True
        value = self.expr(init)
        if value["t"] != t and not (self.java and value["t"] == ["opt", t]):
            value = self.fit(value, t, s)
        if (init["k"] == "emptymap" and init.get("ordered")) or init["k"] == "call":
            self.ordered.add(s["id"])
        name = self.bind(s["id"], s["name"], value["t"])
        return [{"s": "let", "n": name, "e": value}], True

    def forget(self, id_: str) -> None:
        self.known = {k: v for k, v in self.known.items() if f'"{id_}"' not in k}

    def s_set(self, s: Node) -> tuple[list[Stmt], bool]:
        lhs = self.facts.through(s["lhs"])
        if lhs["k"] == "var":
            value = self.expr(s["e"], slots=s.get("compound", False))
            t = self.types[lhs["id"]]
            self.forget(lhs["id"])
            return [{"s": "let", "n": self.names[lhs["id"]], "e": self.fit(value, t, s)}], True
        value = self.expr(s["e"], slots=s.get("compound", False))
        value = self.fit(value, lhs["t"], s)
        if lhs["k"] == "slot":
            key = self.expr(lhs["key"])
            if self.fails(value) and self.fails(key):  # C++17 works out the right side first
                name = self.fresh("new")
                return [{"s": "let", "n": name, "e": value}, *self.change(lhs["m"], lambda now: op("dictset", now, key, var(name, value["t"])))], True
            return self.change(lhs["m"], lambda now: op("dictset", now, key, value)), True
        before: list[Stmt] = []
        if self.fails(value):
            # The new value is worked out before the last position is checked. In Java the rest of the
            # path comes even before that; in C++17 the whole path comes after the value.
            if self.java and not s.get("compound") and (self.fails(self.expr(lhs["e"], slots=True)) or self.fails(self.expr(lhs["i"]))):
                raise stop(s, "both the position and the value can fail; put the value in a variable first")
            name = self.fresh("new")
            before = [{"s": "let", "n": name, "e": value}]
            value = var(name, value["t"])
        return before + self.change(lhs, lambda _now: value), True

    def s_push(self, s: Node) -> tuple[list[Stmt], bool]:
        value = self.want(s["e"], s["lhs"]["t"][1])
        lhs = self.facts.through(s["lhs"])
        return self.change(lhs, lambda now: op("append", now, {"k": "list", "es": [value], "t": now["t"]})), True

    def s_put(self, s: Node) -> tuple[list[Stmt], bool]:
        key = self.want(s["key"], s["m"]["t"][1])
        value = self.want(s["e"], s["m"]["t"][2])
        self.only_one_fails(s, [key, value])
        return self.change(self.facts.through(s["m"]), lambda now: op("dictset", now, key, value)), True

    def s_merge(self, s: Node) -> tuple[list[Stmt], bool]:
        """Java `map.merge(key, value, T::sum)`."""
        key = self.want(s["key"], s["m"]["t"][1])
        value = self.want(s["e"], s["m"]["t"][2])
        self.only_one_fails(s, [key, value])
        x = self.fresh("old")

        def merged(now: Expr) -> Expr:
            total = op("fadd" if value["t"] == "float" else "madd", var(x, value["t"]), value)
            return op("dictset", now, key, {"k": "match", "e": op("dictget?", now, key), "v": x, "some": total, "none": value, "t": value["t"]})

        return self.change(s["m"], merged), True

    def s_sort(self, s: Node) -> tuple[list[Stmt], bool]:
        t = s["lhs"]["t"][1]
        name = "msorted" if machine(t) else ("fsorted" if self.java else "csortf") if t == "float" else None
        if name is None:
            raise stop(s, f"sorting a list of {show_type(t)} is not supported")
        return self.change(self.facts.through(s["lhs"]), lambda now: op(name, now)), True

    def s_refill(self, s: Node) -> tuple[list[Stmt], bool]:
        """Java `Arrays.fill`."""
        value = self.want(s["e"], s["lhs"]["t"][1])
        if self.fails(value):
            raise stop(s, "put the value in a variable first")
        x = self.fresh("old")
        return self.change(s["lhs"], lambda now: {"k": "map", "x": x, "src": now, "body": value, "t": now["t"]}), True

    def change(self, path: Node, make: Any) -> list[Stmt]:
        """The statement that gives the path's variable its new value. `make` turns the old part into the new one."""
        kind = path["k"]
        if kind == "var":
            name = self.names[path["id"]]
            self.forget(path["id"])
            return [{"s": "let", "n": name, "e": make(var(name, self.types[path["id"]]))}]
        x = self.fresh("cell")
        inner = var(x, path["t"])
        if kind == "field":
            return self.change(path["e"], lambda now: {"k": "upd", "e": now, "f": path["f"], "v": make({"k": "field", "e": now, "f": path["f"], "t": path["t"]}), "t": now["t"]})
        if kind == "get":
            at = self.whole(self.expr(path["i"]))
            return self.change(path["e"], lambda now: {"k": "idxmodify", "kind": path["kind"], "e": now, "i": at, "x": x, "body": make(inner), "t": now["t"]})
        if kind == "slot":
            key = self.expr(path["key"])
            new = self.want(path["new"], path["t"])
            return self.change(path["m"], lambda now: {"k": "dictmodify", "e": op("dictsetdefault", now, key, new), "i": key, "x": x, "body": make(inner), "t": now["t"]})
        raise stop(path, "this can't be changed in place; store the new value under its key instead")

    # Tests that show an optional value to be there

    def seen(self, test: Node) -> tuple[Node, bool] | None:
        """`x == null` gives (x, True), and `x != null`, `x.has_value()` give (x, False)."""
        if test["k"] == "not":
            inner = self.seen(test["e"])
            return (inner[0], not inner[1]) if inner else None
        if test["k"] == "isnull" and self.steady(test["e"]):
            return test["e"], True
        return None

    def steady(self, node: Node) -> bool:
        """A variable, or a field of one, that nothing changes."""
        if node["k"] == "field":
            return self.steady(node["e"])
        return node["k"] == "var" and node["id"] not in self.facts.changed and not self.facts.assigned.get(node["id"]) and node["id"] not in self.facts.refs

    @staticmethod
    def key(node: Node) -> str:
        return json.dumps([node["f"], Function.key(node["e"])]) if node["k"] == "field" else json.dumps([node["id"]])

    def s_if(self, s: Node) -> tuple[list[Stmt], bool]:
        found = self.seen(s["c"])
        before = dict(self.known)
        if found and self.key(found[0]) not in self.known:
            subject, absent = found
            value = self.expr(subject)
            if value["t"][0] != "opt":
                raise stop(s, "this is never null in the model; remove the test")
            name = self.fresh("got")
            there, missing = (s["b"], s["a"]) if absent else (s["a"], s["b"])
            self.known[self.key(subject)] = var(name, value["t"][1])
            a, falls_a = self.block(there)
            with_value = self.known
            self.known = dict(before)
            b, falls_b = self.block(missing)
            # After `if (x == null) return ...;` the value is there for the rest of the block.
            self.known = with_value if falls_a and not falls_b else before
            return [{"s": "match", "e": value, "v": name, "a": a, "b": b}], falls_a or falls_b
        c = self.want(s["c"], "bool")
        a, falls_a = self.block(s["a"])
        self.known = dict(before)
        b, falls_b = self.block(s["b"])
        self.known = before
        return [{"s": "if", "c": c, "a": a, "b": b}], falls_a or falls_b

    def s_foreach(self, s: Node) -> tuple[list[Stmt], bool]:
        self.still(s, s["src"], "the loop reads it")
        source = self.expr(s["src"])
        if source["t"][0] == "opt":
            source = self.unwrap(source, "null")
        if source["t"][1] != s["t"]:
            raise stop(s, "give the loop variable the type of the items")
        return self.loop(s, source)

    def s_count(self, s: Node) -> tuple[list[Stmt], bool]:
        self.still(s, s["to"], "the loop counts up to it")
        start, end = self.want(s["from"], s["t"]), self.expr(s["to"])
        if end["t"] != s["t"]:
            raise stop(s, f"the counter is {show_type(s['t'])} and its limit is {show_type(end['t'])}; give both the same type")
        if s["down"] and not MACHINE[s["t"]][1]:
            raise stop(s, "counting down an unsigned number is not supported")
        self.only_one_fails(s, [start, end])
        return self.loop(s, op("mrangedown" if s["down"] else "mrange", start, end))

    def loop(self, s: Node, source: Expr) -> tuple[list[Stmt], bool]:
        name = self.bind(s["id"], s["name"], s["t"])
        before = dict(self.known)
        body, _ = self.block(s["body"])
        self.known = before
        return [{"s": "for", "x": name, "src": source, "body": body}], True

    def still(self, s: Node, node: Node, why: str) -> None:
        inner = Facts({"params": [], "body": s["body"]})
        inner_refs = {**self.facts.refs}
        touched = set(inner.changed) | set(inner.assigned)
        touched |= {r["id"] for name in touched if name in inner_refs and (r := root_of(inner_refs[name]))}
        steady = {id(n["e"]) for n in nodes(node) if n.get("k") == "size" and n["e"]["k"] == "var" and n["e"]["id"] not in inner.resized and n["e"]["id"] not in inner.assigned}
        for n in nodes(self.facts.through(node) if node["k"] in PATHS else node):
            if n.get("k") == "var" and n["id"] in touched and id(n) not in steady:
                raise stop(s, f"{n['name']} is changed while {why}")
        if not self.java and s["s"] == "foreach" and node["k"] in ("field", "get", "unwrap", "mapat") and root_of(node) is None:
            raise stop(s, "looping over a part of a temporary value is not supported; store it first")

    # Expressions

    def fails(self, e: Expr) -> bool:
        return bool(self.ways(e))

    def ways(self, e: Any) -> set[str]:
        """How an expression can fail: "ub" for undefined behaviour, "throw" for anything a program can notice."""
        found: set[str] = set()
        for n in walk(e):
            kind = n.get("k")
            if kind in ("fail", "idx", "idxmodify"):
                found.add("ub" if n["kind"] == "ub" else "throw")
            elif kind == "op":
                name = n["op"]
                if name in ("cadd", "csub", "cmul", "cneg", "cdiv", "crem", "cshl", "cshr", "csortf"):
                    found.add("ub")
                elif name in ("jdiv", "jrem", "filled", "dictget"):
                    found.add("throw")
            elif kind == "toint":
                found.add("ub" if n["n"].startswith("cpp:") else "throw")
            elif kind in ("fnr", "dictmodify"):
                found.add("throw")
            elif kind == "call":
                for inner in self.visit(n["n"])["body"]:
                    found |= self.ways(inner)
        return found

    def only_one_fails(self, node: Node, parts: list[Expr]) -> None:
        """C++ may work out operands in any order, so the order must not be able to show."""
        if self.java:
            return
        ways = [w for w in map(self.ways, parts) if w]
        if len(ways) > 1 and any("throw" in w for w in ways):
            raise stop(node, "C++ doesn't fix the order here and more than one part can fail; use separate variables")

    def want(self, node: Node, t: Type) -> Expr:
        return self.fit(self.expr(node), t, node)

    def fit(self, e: Expr, t: Type, node: Node) -> Expr:
        """The conversions the language makes by itself."""
        if e["t"] == t:
            return e
        if isinstance(t, list) and t[0] == "opt":
            if e["t"] == "null":
                return none(t[1])
            return {"k": "some", "e": self.fit(e, t[1], node), "t": t}
        if isinstance(e["t"], list) and e["t"][0] == "opt" and self.java:
            raise stop(node, "this may be null here; test it for null first")
        if self.java and e["t"] in ("i32", "i64") and t in ("i64", "float"):
            return self.convert(e, t, node)
        raise stop(node, f"expected {show_type(t)} but this is {show_type(e['t'])}")

    def unwrap(self, e: Expr, kind: str) -> Expr:
        name = self.fresh("got")
        t = e["t"][1]
        return {"k": "match", "e": e, "v": name, "some": var(name, t), "none": {"k": "fail", "kind": kind, "t": t}, "t": t}

    def whole(self, e: Expr) -> Expr:
        return lit(e["v"]) if e["k"] == "lit" else {"k": "conv", "e": e, "t": "int"}

    def convert(self, e: Expr, t: Type, node: Node) -> Expr:
        source = e["t"]
        if source == t:
            return e
        if e["k"] == "lit" and machine(source):
            if machine(t):
                return {**e, "t": t, "v": wrap(e["v"], t)}
            if t == "float" and abs(e["v"]) <= 1 << 53:
                return lit(float(e["v"]))
        if machine(source) and machine(t):
            return {"k": "conv", "e": e, "t": t}
        if machine(source) and t == "float":
            return op("ofint", self.whole(e))
        if source == "float" and machine(t):
            kind = "java:d2i" if t == "i32" else "java:d2l"
            return {"k": "conv", "e": {"k": "toint", "n": kind if self.java else f"cpp:{t}", "as": [e], "t": "int"}, "t": t}
        if source == "bool" and machine(t):
            return {"k": "if", "c": e, "a": {"k": "lit", "t": t, "v": 1}, "b": {"k": "lit", "t": t, "v": 0}, "t": t}
        if machine(source) and t == "bool":
            return op("not", op("meq", e, {"k": "lit", "t": source, "v": 0}))
        raise stop(node, f"a cast from {show_type(source)} to {show_type(t)} is not supported")

    def expr(self, node: Node, slots: bool = False) -> Expr:
        self.slots = slots
        if node["k"] in ("var", "field") and self.steady(node):
            known = self.known.get(self.key(node))
            if known is not None:
                return known
        return getattr(self, f"e_{node['k']}")(node)

    def e_lit(self, n: Node) -> Expr:
        return {"k": "lit", "t": n["t"], "v": n["v"]}

    def e_null(self, n: Node) -> Expr:
        return {"k": "null", "t": "null"} if n["t"] == "null" else none(n["t"][1])

    def e_var(self, n: Node) -> Expr:
        if n["id"] in self.facts.refs:
            return self.expr(self.facts.refs[n["id"]], slots=True)
        if n["id"] in self.names:
            return var(self.names[n["id"]], self.types[n["id"]])
        if n["id"] in self.p.constants:
            return self.want(self.p.constants[n["id"]], n["t"])
        raise stop(n, f"{n['name']} is not a local variable, a parameter or a constant")

    def pair(self, n: Node) -> tuple[Expr, Expr]:
        slots = self.slots
        a = self.expr(n["a"], slots)
        b = self.expr(n["b"], slots)
        self.only_one_fails(n, [a, b])
        return a, b

    def promoted(self, a: Expr, b: Expr, n: Node) -> tuple[Expr, Expr]:
        """Java's binary numeric promotion. C++ operands come with their casts written out."""
        if a["t"] == b["t"]:
            return a, b
        if self.java and {a["t"], b["t"]} <= {"i32", "i64", "float"}:
            t = "float" if "float" in (a["t"], b["t"]) else "i64"
            return self.convert(a, t, n), self.convert(b, t, n)
        raise stop(n, f"{show_type(a['t'])} and {show_type(b['t'])} don't go together here")

    def e_bin(self, n: Node) -> Expr:
        a, b = self.pair(n)
        sign = n["op"]
        if sign in ("<<", ">>", ">>>"):
            if not machine(a["t"]) or not machine(b["t"]):
                raise stop(n, "shifts need integers")
            if self.java:
                return op({"<<": "mshl", ">>": "mshr", ">>>": "mushr"}[sign], a, self.convert(b, a["t"], n))
            return op({"<<": "cshl", ">>": "cshr"}[sign], a, self.whole(b))
        a, b = self.promoted(a, b, n)
        t = a["t"]
        if t == "float":
            if sign not in "+-*/":
                raise stop(n, f"{sign} on floating-point numbers is not supported")
            return op({"+": "fadd", "-": "fsub", "*": "fmul", "/": "fdiv"}[sign], a, b)
        if t == "bool" and sign in "&|^":
            raise stop(n, "use && and || on booleans")
        if not machine(t):
            raise stop(n, f"{sign} on {show_type(t)} is not supported")
        if sign in "&|^":
            return op({"&": "mand", "|": "mor", "^": "mxor"}[sign], a, b)
        if sign in "/%":
            return op(("jdiv" if sign == "/" else "jrem") if self.java else ("cdiv" if sign == "/" else "crem"), a, b)
        wraps = self.java or not MACHINE[t][1]
        return op(("m" if wraps else "c") + {"+": "add", "-": "sub", "*": "mul"}[sign], a, b)

    def e_cmp(self, n: Node) -> Expr:
        a, b = self.promoted(*self.pair(n), n)
        sign = n["op"]
        if sign == "!=":
            return op("not", self.e_cmp({**n, "op": "=="}))
        if sign in (">", ">="):
            a, b, sign = b, a, {">": "<", ">=": "<="}[sign]
        which = {"==": "eq", "<": "lt", "<=": "le"}[sign]
        if a["t"] == "bool" and which == "eq":
            return op("beq", a, b)
        if a["t"] == "float":
            return op("f" + which, a, b)
        if machine(a["t"]):
            return op("m" + which, a, b)
        raise stop(n, f"comparing {show_type(a['t'])} with {n['op']} is not supported")

    def e_and(self, n: Node) -> Expr:
        return self.both(n, "and")

    def e_or(self, n: Node) -> Expr:
        return self.both(n, "or")

    def both(self, n: Node, which: str) -> Expr:
        """`x != null && f(x)`: the test on the left counts on the right."""
        found = self.seen(n["a"])
        if found and found[1] == (which == "or") and self.key(found[0]) not in self.known:
            subject = self.expr(found[0])
            name = self.fresh("got")
            before = dict(self.known)
            self.known[self.key(found[0])] = var(name, subject["t"][1])
            right = self.want(n["b"], "bool")
            self.known = before
            return {"k": "match", "e": subject, "v": name, "some": right, "none": lit(which == "or"), "t": "bool"}
        return op(which, self.want(n["a"], "bool"), self.want(n["b"], "bool"))

    def e_not(self, n: Node) -> Expr:
        e = self.want(n["e"], "bool")
        return e["as"][0] if e.get("op") == "not" else op("not", e)

    def e_neg(self, n: Node) -> Expr:
        e = self.expr(n["e"])
        if e["t"] == "float":
            return op("fneg", e)
        return op("mneg" if self.java or not MACHINE[e["t"]][1] else "cneg", e)

    def e_inv(self, n: Node) -> Expr:
        return op("mnot", self.expr(n["e"]))

    def e_abs(self, n: Node) -> Expr:
        e = self.expr(n["e"])
        if e["t"] == "float":
            return op("fabs", e)
        zero = {"k": "lit", "t": e["t"], "v": 0}
        return {"k": "if", "c": op("mlt", e, zero), "a": op("mneg" if self.java else "cneg", e), "b": e, "t": e["t"]}

    def e_minmax(self, n: Node) -> Expr:
        a, b = self.promoted(*self.pair(n), n)
        if machine(a["t"]):
            return op("m" + n["op"], a, b)
        if a["t"] != "float":
            raise stop(n, f"{n['op']} of {show_type(a['t'])} is not supported")
        if self.java:
            return {"k": "fn", "n": f"Math.{n['op']}", "as": [a, b], "t": "float"}
        return op("pyfmax" if n["op"] == "max" else "pyfmin", a, b)

    def e_cond(self, n: Node) -> Expr:
        found = self.seen(n["c"])
        if found and self.key(found[0]) not in self.known:
            subject = self.expr(found[0])
            name = self.fresh("got")
            before = dict(self.known)
            self.known[self.key(found[0])] = var(name, subject["t"][1])
            there = self.want(n["b"] if found[1] else n["a"], n["t"])
            self.known = before
            missing = self.want(n["a"] if found[1] else n["b"], n["t"])
            return {"k": "match", "e": subject, "v": name, "some": there, "none": missing, "t": n["t"]}
        return {"k": "if", "c": self.want(n["c"], "bool"), "a": self.want(n["a"], n["t"]), "b": self.want(n["b"], n["t"]), "t": n["t"]}

    def e_cast(self, n: Node) -> Expr:
        return self.convert(self.expr(n["e"]), n["t"], n)

    def container(self, node: Node) -> Expr:
        """A list, map or record that is about to be used."""
        e = self.expr(node, self.slots)
        return self.unwrap(e, "null") if self.java and isinstance(e["t"], list) and e["t"][0] == "opt" else e

    def e_get(self, n: Node) -> Expr:
        base = self.container(n["e"])
        at = self.expr(n["i"])
        self.only_one_fails(n, [base, at])
        return {"k": "idx", "kind": n["kind"], "e": base, "i": self.whole(at), "t": base["t"][1]}

    def e_field(self, n: Node) -> Expr:
        return {"k": "field", "e": self.container(n["e"]), "f": n["f"], "t": n["t"]}

    def e_size(self, n: Node) -> Expr:
        base = self.container(n["e"])
        return {"k": "conv", "e": op("dictlen" if base["t"][0] == "dict" else "len", base), "t": self.p.longest}

    def parts(self, n: Node, args: list[Node], types: list[Type], ordered: bool = False) -> list[Expr]:
        made = [self.want(a, t) for a, t in zip(args, types, strict=True)]
        if not ordered:
            self.only_one_fails(n, made)
        return made

    def e_new(self, n: Node) -> Expr:
        fields = self.p.structs[n["r"]]
        if len(fields) != len(n["as"]):
            raise stop(n, f"give {n['r']} all of its fields, in order")
        values = self.parts(n, n["as"], [t for _, t in fields], ordered=True)
        return {"k": "rec", "r": n["r"], "fs": {f: v for (f, _), v in zip(fields, values, strict=True)}, "t": n["t"]}

    def e_tuple(self, n: Node) -> Expr:
        return {"k": "tup", "es": self.parts(n, n["es"], n["t"][1:], ordered=bool(n.get("ordered"))), "t": n["t"]}

    def e_proj(self, n: Node) -> Expr:
        return {"k": "proj", "e": self.container(n["e"]), "i": n["i"], "t": n["t"]}

    def e_listof(self, n: Node) -> Expr:
        return {"k": "list", "es": self.parts(n, n["es"], [n["t"][1]] * len(n["es"]), ordered=True), "t": n["t"]}

    def e_fill(self, n: Node) -> Expr:
        size, x = self.expr(n["n"]), self.want(n["x"], n["t"][1])
        self.only_one_fails(n, [size, x])
        made = op("filled", self.whole(size), x)
        if self.java or n["n"]["k"] in ("size", "lit"):
            return made
        # std::length_error, as for a negative int that was cast to size_t.
        fits = op("mlt", size, {"k": "lit", "t": "u64", "v": 1 << 63})
        return {"k": "if", "c": fits, "a": made, "b": {"k": "fail", "kind": "value", "t": n["t"]}, "t": n["t"]}

    def e_copy(self, n: Node) -> Expr:
        return self.container(n["e"])

    def e_call(self, n: Node) -> Expr:
        fn = self.visit(n["n"])
        return {"k": "call", "n": n["n"], "as": self.parts(n, n["as"], [t for _, t in fn["params"]]), "t": fn["ret"]}

    def e_math(self, n: Node) -> Expr:
        return {"k": "fn", "n": n["n"], "as": self.parts(n, n["as"], ["float"] * len(n["as"])), "t": "float"}

    def e_emptymap(self, n: Node) -> Expr:
        return {"k": "list", "es": [], "t": n["t"]}

    def e_mapget(self, n: Node) -> Expr:
        base = self.container(n["m"])
        return op("dictget?", base, self.want(n["key"], base["t"][1]))

    def e_mapor(self, n: Node) -> Expr:
        base = self.container(n["m"])
        x = self.fresh("got")
        t = base["t"][2]
        fallback = self.want(n["d"], t)
        if self.fails(fallback):
            raise stop(n, "the default is worked out even when it isn't used, and it can fail; put it in a variable first")
        return {"k": "match", "e": op("dictget?", base, self.want(n["key"], base["t"][1])), "v": x, "some": var(x, t), "none": fallback, "t": t}

    def e_maphas(self, n: Node) -> Expr:
        base = self.container(n["m"])
        return op("dicthas", base, self.want(n["key"], base["t"][1]))

    def e_mapat(self, n: Node) -> Expr:
        base = self.container(n["m"])
        return self.unwrap(op("dictget?", base, self.want(n["key"], base["t"][1])), n["kind"])

    def e_slot(self, n: Node) -> Expr:
        if not self.slots:
            raise stop(n, "reading a missing key this way would add it to the map; use at(), find() or contains()")
        return self.e_mapor({**n, "d": n["new"]})

    def walk_map(self, n: Node, name: str) -> Expr:
        base = self.container(n["m"])
        root = root_of(n["m"])
        if root is None or root["id"] not in self.ordered:
            raise stop(n, "the order of a HashMap is not part of the model; use a LinkedHashMap here")
        return op(name, base)

    def e_entries(self, n: Node) -> Expr:
        return self.walk_map(n, "dictitems")

    def e_keys(self, n: Node) -> Expr:
        return self.walk_map(n, "dictkeys")

    def e_values(self, n: Node) -> Expr:
        return self.walk_map(n, "dictvalues")

    def e_some(self, n: Node) -> Expr:
        return self.want(n["e"], n["t"])

    def e_isnull(self, n: Node) -> Expr:
        e = self.expr(n["e"])
        if self.steady(n["e"]) and self.key(n["e"]) in self.known:
            return lit(False)
        if not isinstance(e["t"], list) or e["t"][0] != "opt":
            raise stop(n, "this is never null in the model; remove the test")
        return {"k": "match", "e": e, "v": self.fresh("got"), "some": lit(False), "none": lit(True), "t": "bool"}

    def e_unwrap(self, n: Node) -> Expr:
        e = self.expr(n["e"])
        return self.unwrap(e, n["kind"]) if isinstance(e["t"], list) and e["t"][0] == "opt" else e

    def e_valueor(self, n: Node) -> Expr:
        e = self.expr(n["e"])
        fallback = self.want(n["d"], n["t"])
        if self.fails(fallback):
            raise stop(n, "the default can fail; put it in a variable first")
        x = self.fresh("got")
        return {"k": "match", "e": e, "v": x, "some": var(x, n["t"]), "none": fallback, "t": n["t"]}

    def e_text(self, n: Node) -> Expr:
        e = self.expr(n["e"])
        if e["t"] == "str":
            return e
        if machine(e["t"]):
            return op("intstr", self.whole(e))
        if e["t"] == "float":
            return {"k": "fmt", "n": "java:" if self.java else "cpp:", "as": [e], "t": "str"}
        if e["t"] == "bool" and self.java:
            return {"k": "if", "c": e, "a": lit("true"), "b": lit("false"), "t": "str"}
        raise stop(n, f"text for {show_type(e['t'])} is not supported")

    def e_concat(self, n: Node) -> Expr:
        parts = [self.want(x, "str") for x in n["es"]]
        self.only_one_fails(n, parts)
        out = parts[0]
        for p in parts[1:]:
            out = op("concat", out, p)
        return out

    def e_same(self, n: Node) -> Expr:
        a, b = self.want(n["a"], "str"), self.want(n["b"], "str")
        self.only_one_fails(n, [a, b])
        return op("seq", a, b)

    def e_move(self, n: Node) -> Expr:
        return self.expr(n["e"])
