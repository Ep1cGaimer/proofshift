"""C++ through clang's own syntax tree, into the small tree that typed.py describes.

clang has already worked out every type and written every conversion down, so this file mostly
recognises shapes. The project's code must sit in one named namespace and use only standard headers.
"""

from __future__ import annotations

import ast
import json
import re
import subprocess
import tempfile
from pathlib import Path
from typing import Any

from ..ir import MACHINE, Type, Unsupported, float_bits, limits, show_type, wrap
from .typed import Node, stop

FLAGS = ["-std=c++20", "-Wno-everything"]
WRAPPERS = ("ParenExpr", "ExprWithCleanups", "MaterializeTemporaryExpr", "CXXBindTemporaryExpr", "ConstantExpr")
CASTS = ("ImplicitCastExpr", "CXXStaticCastExpr", "CStyleCastExpr", "CXXFunctionalCastExpr")
SAME = ("LValueToRValue", "NoOp", "FunctionToPointerDecay", "ConstructorConversion", "DerivedToBase", "UserDefinedConversion", "ArrayToPointerDecay", "BuiltinFnToFnPtr")
NUMBERS = {
    "int": "i32", "long": "i64", "long long": "i64", "unsigned int": "u32", "unsigned long": "u64", "unsigned long long": "u64",
    "int32_t": "i32", "int64_t": "i64", "uint32_t": "u32", "uint64_t": "u64", "size_t": "u64", "ptrdiff_t": "i64",
    "double": "float", "bool": "bool", "string": "str", "nullopt_t": "null",
}  # fmt: skip
MATH = {"sqrt", "cbrt", "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "exp", "exp2", "expm1", "log", "log2", "log10", "log1p", "pow", "hypot", "floor", "ceil", "trunc", "round", "rint", "fmod"}  # fmt: skip
THROWS = {"invalid_argument": "value", "domain_error": "value", "length_error": "value", "out_of_range": "index"}
BANNED = r"\b(namespace|using|extern|asm|template|operator|class|struct|union|enum|typedef|friend|goto|static|thread_local|volatile|mutable|try|new|delete|reinterpret_cast|const_cast|typeid|co_\w+|__\w+|_[A-Z]\w*)\b|\[\s*\["


def plain_text(text: str) -> str:
    """The code without comments, and with strings emptied. Offsets don't change."""

    def blank(match: re.Match[str]) -> str:
        found = match[0]
        if found.startswith("/"):
            return re.sub(r"[^\n]", " ", found)
        return found[0] + " " * (len(found) - 2) + found[-1]

    if re.search(r'\w*R"', text) or "\\\n" in text or re.search(r"<%|%>|<:|:>|%:", text):
        raise Unsupported("raw strings, joined lines and digraphs are not supported")
    return re.sub(r'//[^\n]*|/\*.*?\*/|"(?:\\.|[^"\\\n])*"|\'(?:\\.|[^\'\\\n])*\'', blank, text, flags=re.DOTALL)


def check_file(name: str, text: str, files: list[str]) -> str:
    """Only includes and one namespace may stand at the top. Gives the namespace's name."""
    lines = []
    for number, line in enumerate(plain_text(text).split("\n"), 1):
        if line.lstrip().startswith("#"):
            real = text.split("\n")[number - 1].strip()
            own = re.fullmatch(r'#include "([^"]+)"', real)
            if not (real == "#pragma once" or re.fullmatch(r"#include <[a-z_]+>.*", real) or (own and own[1] in files)):
                raise Unsupported(f"{name} line {number}: only #pragma once and includes of standard headers and the listed files are supported")
            line = ""
        lines.append(line)
    found = re.fullmatch(r"\s*namespace\s+(\w+)\s*\{(.*)\}\s*", "\n".join(lines), flags=re.DOTALL)
    if not found:
        raise Unsupported(f"{name}: put all code in one named namespace")
    depth = 0
    for c in found[2]:
        depth += {"{": 1, "}": -1}.get(c, 0)
        if depth < 0:
            raise Unsupported(f"{name}: put all code in one named namespace")
    if re.search(r"\b(namespace|using|extern|operator|__\w+)\b", found[2]):
        raise Unsupported(f"{name}: namespace, using, extern and operator are not supported inside the namespace")
    return found[1]


class Unit:
    """What clang sees in the listed files."""

    def __init__(self, sources: list[dict[str, str]]) -> None:
        files = [s["name"] for s in sources]
        self.texts = {s["name"]: s["text"].encode() for s in sources}
        spaces = {check_file(s["name"], s["text"], files) for s in sources}
        if len(spaces) != 1:
            raise Unsupported("all files must use the same namespace")
        self.space = spaces.pop()
        with tempfile.TemporaryDirectory() as folder:
            for s in sources:
                path = Path(folder) / s["name"]
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(s["text"])
            (Path(folder) / "unit.cpp").write_text("".join(f'#include "{f}"\n' for f in files))
            command = ["clang++", *FLAGS, "-fsyntax-only", "-Xclang", "-ast-dump=json", "-Xclang", f"-ast-dump-filter={self.space}::", "unit.cpp"]
            run = subprocess.run(command, cwd=folder, capture_output=True, text=True, timeout=120, check=False)  # noqa: S603
        if run.returncode != 0:
            errors = [line for line in run.stderr.splitlines() if "error:" in line]
            raise Unsupported("it doesn't compile: " + (errors or [run.stderr[-300:]])[0])
        self.nodes: list[Node] = []
        decoder, at, text = json.JSONDecoder(), 0, run.stdout
        while (at := text.find("{", at)) >= 0:
            node, at = decoder.raw_decode(text, at)
            self.nodes.append(node)
        self.line, self.file = 0, ""
        for node in self.nodes:
            self.place(node)
        self.records = {n["name"]: n for n in self.nodes if n["kind"] == "CXXRecordDecl" and n.get("completeDefinition")}
        self.functions: dict[str, list[Node]] = {}
        for n in self.nodes:
            if n["kind"] == "FunctionDecl":
                self.functions.setdefault(n["name"], []).append(n)
        self.own = {n["id"]: n["name"] for found in self.functions.values() for n in found}
        self.globals = {n["id"]: n for n in self.nodes if n["kind"] == "VarDecl"}

    def place(self, node: Any) -> None:
        """clang leaves a line number out when it is the one it printed last."""
        if not isinstance(node, dict):
            return
        for spot in (node.get("loc"), (node.get("range") or {}).get("begin"), (node.get("range") or {}).get("end")):
            for part in ((spot or {}).get("spellingLoc"), (spot or {}).get("expansionLoc")) if spot and "expansionLoc" in spot else (spot,):
                self.line = (part or {}).get("line", self.line)
                self.file = (part or {}).get("file", self.file)
            if spot is not None and spot is (node.get("range") or {}).get("begin"):
                node["line"] = self.line
                node["file"] = self.file.removeprefix("./")
        for child in node.get("inner", []):
            self.place(child)

    def function(self, name: str) -> Node:
        found = [f for f in self.functions.get(name, []) if any(c["kind"] == "CompoundStmt" for c in f.get("inner", []))]
        if not found:
            raise Unsupported(f"{name} is not a function in these files")
        if len(self.functions[name]) > 1:
            raise Unsupported(f"{name} is declared more than once; give each function its own name")
        return found[0]

    def outline(self) -> list[Any]:
        """Everything that is not a function, for checking that a rewrite only adds functions."""
        return [[n["kind"], n.get("name"), (n.get("type") or {}).get("qualType"), [c.get("name") for c in n.get("inner", [])]] for n in self.nodes if n["kind"] != "FunctionDecl"]


def span(node: Node) -> tuple[int, int]:
    end = node["range"]["end"]
    return node["range"]["begin"]["offset"], end["offset"] + end["tokLen"]


def original(sources: list[dict[str, str]], target: str) -> tuple[str, str, int, int]:
    """The file that holds a function, its text, and where it starts and ends, in bytes."""
    node = Unit(sources).function(target)
    start, end = span(node)
    text = next(s["text"] for s in sources if s["name"] == node["file"]).encode()
    return node["file"], text[start:end].decode(), start, end


def splice(sources: list[dict[str, str]], target: str, rewrite: str) -> str:
    """The target's file with the rewrite in it."""
    clean = plain_text(rewrite)
    if "#" in clean:
        raise Unsupported("a rewrite may only contain functions; # is not allowed")
    if banned := re.search(BANNED, clean):
        raise Unsupported(f"{banned[0]} is not allowed in a rewrite")
    depth = 0
    for c in clean:
        depth += {"{": 1, "}": -1}.get(c, 0)
        if depth < 0:
            raise Unsupported("the braces in the rewrite don't match")
    if depth:
        raise Unsupported("the braces in the rewrite don't match")
    before = Unit(sources)
    name, _, start, end = original(sources, target)
    old = next(s["text"] for s in sources if s["name"] == name).encode()
    text = (old[:start] + rewrite.strip().encode() + old[end:]).decode()
    after = Unit([{**s, "text": text} if s["name"] == name else s for s in sources])
    if before.outline() != after.outline():
        raise Unsupported("a rewrite may only contain functions, no types or variables of their own")
    if missing := set(before.functions) - set(after.functions):
        raise Unsupported(f"the rewrite must define {sorted(missing)[0]} exactly once")
    for f, found in after.functions.items():
        if len(found) != (len(before.functions[f]) if f in before.functions else 1):
            raise Unsupported(f"{f} already exists; pick another name for a helper" if f != target else f"the rewrite must define {target} exactly once")

    def head(unit: Unit) -> Any:
        f = unit.function(target)
        return f["type"]["qualType"], [(p["name"], p["type"]["qualType"]) for p in f["inner"] if p["kind"] == "ParmVarDecl"]

    if head(before) != head(after):
        raise Unsupported("keep the function's parameters and types exactly as they were")
    return text


class Reader:
    def __init__(self, unit: Unit) -> None:
        self.unit = unit
        self.structs: dict[str, list[list[Any]]] = {}
        self.defaults: dict[str, list[Node | None]] = {}
        self.finds: dict[str, str] = {}  # iterator variable -> the map it came from
        self.parts: dict[str, Node] = {}  # structured bindings

    def program(self, target: str) -> dict[str, Any]:
        done: dict[str, Any] = {}
        self.waiting = [target]
        while self.waiting:
            name = self.waiting.pop(0)
            if name not in done:
                done[name] = self.function(self.unit.function(name))
        return {"lang": "cpp", "space": self.unit.space, "structs": self.structs, "functions": done}

    # Types

    def type(self, node: Node, raw: bool = False) -> Type:
        text = node["type"].get("desugaredQualType", node["type"]["qualType"])
        try:
            return self.parse(text)
        except Unsupported as error:
            if raw:
                return None
            raise stop(node, str(error)) from None

    def declared(self, v: Node, value: Type) -> Type:
        """A variable's type. With `auto`, clang may only give the library's own name for it, and then it is that of the value."""
        text = v["type"].get("desugaredQualType", v["type"]["qualType"])
        library = re.search(r"\b(value_type|mapped_type|reference|const_reference)\b", text)
        return value if library and self.type(v, raw=True) is None else self.type(v)

    def parse(self, text: str) -> Type:
        text = re.sub(r"\b(const|std|struct|__cxx11|" + self.unit.space + r")\b(::)?", " ", text).replace("&", " ").strip()
        words = re.findall(r"[\w:]+(?:\s+(?:int|long))*|[<>,*()\[\]]", text)

        def read() -> Type:
            name = re.sub(r"\s+", " ", words.pop(0))
            args = []
            if words and words[0] == "<":
                words.pop(0)
                while True:
                    args.append(read())
                    if words.pop(0) == ">":
                        break
            return self.known(name, args, text)

        try:
            made = read()
        except IndexError:
            made = None
        if made is None or words:
            raise Unsupported(f"the type {text} is not supported")
        return made

    def known(self, name: str, args: list[Type], text: str) -> Type:
        name = name.removeprefix("__detail::")
        if name in NUMBERS:
            return NUMBERS[name]
        if name == "basic_string":
            return "str"
        if name in ("allocator", "hash", "equal_to", "less", "char_traits", "char", "true", "false", "0", "1"):
            return ("skip", name)
        if name in ("_Node_iterator", "_Node_const_iterator", "_Rb_tree_iterator", "_Rb_tree_const_iterator") and args[0]:
            return ["found", *args[0][1:]]
        if any(isinstance(a, tuple) for a in args[:1]):
            raise Unsupported(f"the type {text} is not supported")
        if name == "vector":
            if args[0] == "bool":
                raise Unsupported("std::vector<bool> is not supported; use std::vector<int>")
            return ["list", args[0]]
        if name == "optional":
            return ["opt", args[0]]
        if name in ("pair", "tuple"):
            return ["tuple", *args]
        if name in ("map", "unordered_map"):
            if args[0] not in ("i32", "i64", "u32", "u64", "str", "bool"):
                raise Unsupported(f"map keys can be integers, bool or std::string, not {show_type(args[0])}")
            return ["dict", args[0], args[1]]
        if name in self.unit.records:
            self.struct(name)
            return ["rec", name]
        raise Unsupported(f"the type {text} is not supported")

    def struct(self, name: str) -> None:
        if name in self.structs:
            return
        record = self.unit.records[name]
        fields: list[list[Any]] = []
        self.structs[name] = fields
        self.defaults[name] = []
        if record.get("bases") or not record.get("definitionData", {}).get("isAggregate"):
            raise stop(record, f"{name} must be a plain struct with public fields and no constructor")
        for part in record.get("inner", []):
            if part["kind"] == "FieldDecl":
                if part.get("isBitfield") or part.get("mutable") or "&" in part["type"]["qualType"]:
                    raise stop(part, "bit fields, references and mutable fields are not supported")
                fields.append([part["name"], self.type(part)])
                self.defaults[name].append((part.get("inner") or [None])[0])

    def zero(self, t: Type, at: Node) -> Node:
        """What `T{}` gives."""
        base = {"t": t, "line": at.get("line")}
        if isinstance(t, str):
            return {"k": "lit", "v": {"bool": False, "str": ""}.get(t, 0), **base}
        if t[0] == "rec":
            self.struct(t[1])
            values = [self.ex(d) if d else self.zero(f, at) for (_, f), d in zip(self.structs[t[1]], self.defaults[t[1]], strict=True)]
            return {"k": "new", "r": t[1], "as": values, **base}
        if t[0] == "tuple":
            return {"k": "tuple", "es": [self.zero(p, at) for p in t[1:]], **base}
        return {"list": {"k": "listof", "es": []}, "dict": {"k": "emptymap"}, "opt": {"k": "null"}}[t[0]] | base

    # Functions and statements

    def function(self, f: Node) -> Node:
        kind = f["type"]["qualType"]
        if "noexcept" in kind or f.get("variadic") or f.get("storageClass") == "extern":
            raise stop(f, f"{f['name']}: noexcept, extern and variadic functions are not supported")
        ret = kind[: kind.index("(")].strip()
        if ret.endswith(("&", "*")):
            raise stop(f, f"{f['name']}: returning a reference or a pointer is not supported")
        params = []
        for p in f["inner"]:
            if p["kind"] == "ParmVarDecl":
                text = p["type"]["qualType"]
                if "&&" in text or "*" in text or (text.endswith("&") and not text.startswith("const ")):
                    raise stop(p, f"parameter {p.get('name')}: only values and const references are supported")
                params.append({"id": p["id"], "name": p.get("name", "unused"), "t": self.type(p)})
        try:
            made = self.parse(ret if ret != "auto" else "auto")
        except Unsupported as error:
            raise stop(f, str(error)) from None
        body = next(c for c in f["inner"] if c["kind"] == "CompoundStmt")
        return {"params": params, "ret": made, "body": self.block(body), "line": f["line"]}

    def block(self, s: Node | None) -> list[Node]:
        if not s or "kind" not in s:
            return []
        out: list[Node] = []
        for x in s.get("inner", []) if s["kind"] == "CompoundStmt" else [s]:
            self.statement(x, out)
        return out

    def statement(self, s: Node, out: list[Node]) -> None:
        kind = s["kind"]
        line = {"line": s.get("line")}
        if kind == "CompoundStmt":
            out.append({"s": "block", "body": self.block(s), **line})
        elif kind == "DeclStmt":
            for v in s["inner"]:
                self.declare(v, out)
        elif kind == "IfStmt":
            self.branch(s, out)
        elif kind == "ReturnStmt":
            if not s.get("inner"):
                raise stop(s, "return needs a value")
            out.append({"s": "ret", "e": self.ex(s["inner"][0]), **line})
        elif kind == "BreakStmt":
            out.append({"s": "break", **line})
        elif kind == "ContinueStmt":
            out.append({"s": "cont", **line})
        elif kind == "CXXForRangeStmt":
            out.append(self.each(s))
        elif kind == "ForStmt":
            out.append(self.counted(s))
        elif kind != "NullStmt":
            if kind.endswith("Stmt"):
                raise stop(s, f"{kind.removesuffix('Stmt').lower()} is not supported")
            self.action(self.bare(s), out)

    def branch(self, s: Node, out: list[Node]) -> None:
        inner = list(s["inner"])
        if s.get("isConstexpr") or s.get("hasVar"):
            raise stop(s, "declare the variable before the if")
        body: list[Node] = []
        if s.get("hasInit"):
            self.statement(inner.pop(0), body)
        body.append({"s": "if", "c": self.ex(inner[0]), "a": self.block(inner[1]), "b": self.block(inner[2] if len(inner) > 2 else None), "line": s.get("line")})
        out += body if len(body) == 1 else [{"s": "block", "body": body, "line": s.get("line")}]

    def declare(self, v: Node, out: list[Node]) -> None:
        if v["kind"] not in ("VarDecl", "DecompositionDecl"):
            raise stop(v, "only variables can be declared inside a function")
        if v.get("storageClass") or v.get("tls"):
            raise stop(v, "static variables are not supported")
        inner = [x for x in v.get("inner", []) if x["kind"] != "BindingDecl"]
        if not inner:
            raise stop(v, f"give {v.get('name')} a starting value; reading a variable without one is undefined")
        text = v["type"]["qualType"]
        value = self.ex(inner[0], self.type(v, raw=True))
        t = self.declared(v, value["t"])
        made: Node = {"s": "decl", "id": v["id"], "name": v.get("name", "parts"), "t": t, "init": value, "line": v.get("line")}
        if t[0] == "found":
            if value["k"] != "mapget":
                raise stop(v, "an iterator must come straight from find")
            made |= {"t": value["t"], "ref": "const"}
            self.finds[v["id"]] = self.same_map(value["m"])
        elif text.rstrip().endswith("&") and self.lvalue(inner[0]):
            made["ref"] = "const" if text.startswith("const ") else "mut"
        self.bindings(v, t)
        out.append(made)

    def bindings(self, v: Node, t: Type) -> None:
        """`auto [a, b] = pair` gives names to the parts of one hidden variable."""
        whole = {"k": "var", "id": v["id"], "name": v.get("name", "parts"), "t": t, "line": v.get("line")}
        for i, part in enumerate(x for x in v.get("inner", []) if x["kind"] == "BindingDecl"):
            if t[0] == "tuple":
                self.parts[part["id"]] = {**whole, "k": "proj", "e": whole, "i": i, "t": t[1 + i]}
            elif t[0] == "rec":
                f, ft = self.structs[t[1]][i]
                self.parts[part["id"]] = {**whole, "k": "field", "e": whole, "f": f, "t": ft}
            else:
                raise stop(v, "this structured binding is not supported")

    def lvalue(self, node: Node) -> bool:
        while node["kind"] in (*WRAPPERS, *CASTS):
            if node["kind"] == "MaterializeTemporaryExpr" or node.get("castKind") not in (None, "NoOp"):
                return False
            node = node["inner"][0]
        if node["kind"] in ("CallExpr", "ConditionalOperator") and node.get("valueCategory") == "lvalue":
            raise stop(node, "a reference to one of several values is not supported; make a copy")
        return node.get("valueCategory") == "lvalue"

    @staticmethod
    def same_map(m: Node) -> str:
        def strip(n: Any) -> Any:
            if isinstance(n, dict):
                return {k: strip(v) for k, v in n.items() if k != "line"}
            return [strip(x) for x in n] if isinstance(n, list) else n

        return json.dumps(strip(m), sort_keys=True)

    def each(self, s: Node) -> Node:
        init, source, _, _, _, _, item, body = s["inner"]
        if init.get("kind"):
            raise stop(s, "declare the variable before the loop")
        v = item["inner"][0]
        src = self.ex(source["inner"][0]["inner"][0])
        if src["t"][0] != "list":
            raise stop(s, "only a std::vector can be looped over; the order of a map is not part of the model")
        t = self.declared(v, src["t"][1])
        self.bindings(v, t)
        return {"s": "foreach", "id": v["id"], "name": v.get("name", "parts"), "t": t, "src": src, "body": self.block(body), "line": s.get("line")}

    def counted(self, s: Node) -> Node:
        shape = "a for loop must look like for (int i = a; i < b; ++i) or for (int i = a; i > b; --i), with a counter of the same type as its limit"
        start, extra, test, step, body = s["inner"]
        if extra.get("kind") or start.get("kind") != "DeclStmt" or len(start["inner"]) != 1 or not test.get("kind") or not step.get("kind"):
            raise stop(s, shape)
        v = start["inner"][0]
        test, step = self.bare(test), self.bare(step)
        t = self.type(v)
        if t not in MACHINE or not v.get("inner") or test["kind"] != "BinaryOperator" or test["opcode"] not in ("<", "<=", ">", ">="):
            raise stop(s, shape)
        up = test["opcode"] in ("<", "<=")
        sign = "+" if up else "-"
        by = self.bare(step["inner"][0]) if step.get("inner") else {}
        steps = (step["kind"] == "UnaryOperator" and step["opcode"] == sign * 2) or (
            step["kind"] == "CompoundAssignOperator" and step["opcode"] == sign + "=" and self.ex(step["inner"][1]).get("v") == 1 and self.type(step) == t
        )
        left = self.ex(test["inner"][0])
        if not steps or self.reference(by) != v["id"] or left.get("id") != v["id"]:
            raise stop(s, shape)
        to = self.ex(test["inner"][1])
        if "=" in test["opcode"]:
            moved = to.get("v", 0) + (1 if up else -1)
            if to["k"] != "lit" or not limits(t)[0] <= moved <= limits(t)[1]:
                raise stop(s, "write i < limit + 1; with <= the loop never ends when the limit is the largest number" if up else "write i > limit - 1; with >= the loop never ends when the limit is the smallest number")
            to = {**to, "v": moved}
        return {"s": "count", "id": v["id"], "name": v["name"], "t": t, "from": self.ex(v["inner"][0]), "to": to, "down": not up, "body": self.block(body), "line": s.get("line")}

    @staticmethod
    def reference(node: Node) -> str | None:
        return node["referencedDecl"]["id"] if node.get("kind") == "DeclRefExpr" else None

    def place(self, node: Node) -> Node:
        """Something that can be changed."""
        made = self.ex(node)
        inside = made
        while inside["k"] in ("get", "field", "slot", "unwrap", "mapat", "proj"):
            if inside["k"] not in ("get", "field", "slot"):
                raise stop(node, "a map entry behind an iterator, an optional's value and a pair can't be changed in place; store a new value instead")
            inside = inside["m"] if inside["k"] == "slot" else inside["e"]
        if inside["k"] != "var":
            raise stop(node, "only parts of local variables can be changed")
        return made

    def action(self, e: Node, out: list[Node]) -> None:
        kind = e["kind"]
        line = {"line": e.get("line")}
        if kind == "BinaryOperator" and e["opcode"] == "=":
            lhs = self.place(e["inner"][0])
            out.append({"s": "set", "lhs": lhs, "e": self.ex(e["inner"][1]), **line})
        elif kind == "CompoundAssignOperator":
            lhs, rhs = self.place(e["inner"][0]), self.ex(e["inner"][1])
            wide = self.parse(e["computeLHSType"].get("desugaredQualType", e["computeLHSType"]["qualType"]))
            left = lhs if wide == lhs["t"] else {"k": "cast", "e": lhs, "t": wide, **line}
            value = {"k": "bin", "op": e["opcode"][:-1], "a": left, "b": rhs, "t": wide, **line}
            out.append({"s": "set", "lhs": lhs, "e": value if wide == lhs["t"] else {"k": "cast", "e": value, "t": lhs["t"], **line}, "compound": True, **line})
        elif kind == "UnaryOperator" and e["opcode"] in ("++", "--"):
            lhs = self.place(e["inner"][0])
            one = {"k": "lit", "t": lhs["t"], "v": float_bits(1.0) if lhs["t"] == "float" else 1, **line}
            out.append({"s": "set", "lhs": lhs, "e": {"k": "bin", "op": e["opcode"][0], "a": lhs, "b": one, "t": lhs["t"], **line}, "compound": True, **line})
        elif kind == "CXXThrowExpr" and e.get("inner"):
            name = e["inner"][0]["type"]["qualType"].removeprefix("std::")
            if name not in THROWS:
                raise stop(e, f"throw is supported for {', '.join(sorted(THROWS))}")
            out.append({"s": "fail", "kind": THROWS[name], **line})
        elif kind == "CXXOperatorCallExpr" and self.operator(e) in ("=", "+="):
            lhs, value = self.place(e["inner"][1]), None
            value = self.ex(e["inner"][2], lhs["t"])
            if self.operator(e) == "+=":
                value = {"k": "concat", "es": [lhs, value], "t": "str", **line}
            out.append({"s": "set", "lhs": lhs, "e": value, "compound": self.operator(e) == "+=", **line})
        elif kind == "CXXMemberCallExpr":
            self.changing(e, out)
        elif kind == "CallExpr" and self.callee(e)[0] in ("sort", "fill") and self.callee(e)[1] is None:
            args = e["inner"][1:]
            whole = self.whole(args[0], args[1])
            if whole is None or len(args) != {"sort": 2, "fill": 3}[self.callee(e)[0]]:
                raise stop(e, "sort and fill work on a whole vector, from begin() to end(), without a comparison of your own")
            extra = {"s": "refill", "e": self.to(self.ex(whole)["t"][1], self.ex(args[2]))} if len(args) == 3 else {"s": "sort"}
            out.append({**extra, "lhs": self.place(whole), **line})
        else:
            raise stop(e, "this statement is not supported")

    def changing(self, e: Node, out: list[Node]) -> None:
        member = self.bare(e["inner"][0])
        name, args = member["name"], [a for a in e["inner"][1:] if a["kind"] != "CXXDefaultArgExpr"]
        line = {"line": e.get("line")}
        base = self.ex(member["inner"][0])
        t = base["t"]
        if t[0] == "list" and name == "reserve":
            if self.ex(args[0])["k"] not in ("size", "lit"):
                raise stop(e, "reserve is supported for the size of a vector or a plain number")
            return
        lhs = self.place(member["inner"][0])
        if t[0] == "list" and name in ("push_back", "emplace_back"):
            if name == "emplace_back" and not isinstance(t[1], str):
                value = self.construct(t[1], [self.ex(a) for a in args], e)
            else:
                value = self.to(t[1], self.ex(args[0], t[1]))
            out.append({"s": "push", "lhs": lhs, "e": value, **line})
        elif t[0] in ("list", "dict") and name == "clear":
            out.append({"s": "set", "lhs": lhs, "e": self.zero(t, e), **line})
        elif t[0] == "list" and name == "assign" and len(args) == 2:
            out.append({"s": "set", "lhs": lhs, "e": {"k": "fill", "n": self.ex(args[0]), "x": self.ex(args[1], t[1]), "t": t, **line}, **line})
        else:
            raise stop(e, f"calling {name} as a statement is not supported")

    # Expressions

    @staticmethod
    def bare(node: Node) -> Node:
        while node["kind"] in WRAPPERS or (node["kind"] in CASTS and node.get("castKind") in SAME):
            node = node["inner"][0]
        return node

    def operator(self, e: Node) -> str:
        """The operator of a CXXOperatorCallExpr. One of the project's own can't exist: check_file refuses it."""
        return self.bare(e["inner"][0])["referencedDecl"]["name"].removeprefix("operator")

    def callee(self, e: Node) -> tuple[str, str | None]:
        """A called function's name, and the same name again when it is the project's own."""
        f = self.bare(e["inner"][0])
        if f["kind"] != "DeclRefExpr" or f["referencedDecl"]["kind"] not in ("FunctionDecl", "CXXMethodDecl"):
            raise stop(e, "this call is not supported")
        return f["referencedDecl"]["name"], self.unit.own.get(f["referencedDecl"]["id"])

    def whole(self, a: Node, b: Node) -> Node | None:
        """The vector in `v.begin(), v.end()`."""
        ends = [self.bare(x) for x in (a, b)]
        bases = []
        for x, name in zip(ends, ("begin", "end"), strict=True):
            if x["kind"] != "CXXMemberCallExpr" or self.bare(x["inner"][0]).get("name") != name:
                return None
            bases.append(self.bare(x["inner"][0])["inner"][0])
        return bases[0] if self.same_map(self.ex(bases[0])) == self.same_map(self.ex(bases[1])) else None

    def ex(self, node: Node, want: Type = None) -> Node:
        """An expression. `want` is the type of the place it goes to, for `{}` and std::nullopt."""
        e = self.bare(node)
        made = getattr(self, f"x_{e['kind']}", None)
        if made is None:
            raise stop(e, f"{e['kind']} is not supported inside an expression")
        out = made(e)
        out.setdefault("line", e.get("line"))
        if want and out["k"] == "null" and out["t"] == "null":
            out["t"] = want
        return out

    def x_IntegerLiteral(self, e: Node) -> Node:
        return {"k": "lit", "t": self.type(e), "v": int(e["value"])}

    def x_FloatingLiteral(self, e: Node) -> Node:
        return {"k": "lit", "t": self.type(e), "v": float_bits(float(e["value"]))}

    def x_CXXBoolLiteralExpr(self, e: Node) -> Node:
        return {"k": "lit", "t": "bool", "v": bool(e["value"])}

    def x_StringLiteral(self, e: Node) -> Node:
        return {"k": "lit", "t": "str", "v": ast.literal_eval("b" + e["value"]).decode()}

    def x_ImplicitValueInitExpr(self, e: Node) -> Node:
        return self.zero(self.type(e), e)

    x_CXXScalarValueInitExpr = x_ImplicitValueInitExpr

    def x_DeclRefExpr(self, e: Node) -> Node:
        d = e["referencedDecl"]
        if d["name"] == "nullopt" and d["id"] not in self.unit.globals:
            return {"k": "null", "t": "null"}
        if d["id"] in self.parts:
            return dict(self.parts[d["id"]])
        if d["id"] in self.unit.globals:
            v = self.unit.globals[d["id"]]
            t = self.type(v)
            if not (v["type"]["qualType"].startswith("const ") and v.get("inner") and isinstance(t, str)):
                raise stop(e, f"{d['name']} is a global variable; only const numbers, booleans and strings are supported")
            return self.ex(v["inner"][0], t)
        if d["kind"] not in ("VarDecl", "ParmVarDecl"):
            raise stop(e, f"{d['name']} is not supported here")
        t = self.type(e, raw=True)
        if t is None:
            t = self.type(e)
        return {"k": "var", "id": d["id"], "name": d["name"], "t": ["opt", t[2]] if t[0] == "found" else t}

    def cast(self, e: Node) -> Node:
        kind, inner = e["castKind"], self.ex(e["inner"][0])
        t = self.type(e)
        if kind not in ("IntegralCast", "IntegralToFloating", "FloatingToIntegral", "IntegralToBoolean"):
            raise stop(e, f"this cast to {show_type(t)} is not supported")
        return self.to(t, inner)

    @staticmethod
    def to(t: Type, e: Node) -> Node:
        """A number as another number type."""
        if e["t"] == t or not isinstance(t, str) or not isinstance(e["t"], str):
            return e
        if e["k"] == "lit" and e["t"] in MACHINE and t in MACHINE:
            return {**e, "t": t, "v": wrap(e["v"], t)}
        return {"k": "cast", "e": e, "t": t, "line": e.get("line")}

    x_ImplicitCastExpr = x_CXXStaticCastExpr = x_CStyleCastExpr = x_CXXFunctionalCastExpr = cast

    def x_MemberExpr(self, e: Node) -> Node:
        base = self.ex(e["inner"][0])
        t = base["t"]
        if base["k"] == "entry":
            if e["name"] == "first":
                raise stop(e, "use the key that was looked up, not first")
            return {"k": "unwrap", "e": base["it"], "kind": "ub", "t": t[2]}
        if t[0] == "tuple":
            i = {"first": 0, "second": 1}[e["name"]]
            return {"k": "proj", "e": base, "i": i, "t": t[1 + i]}
        return {"k": "field", "e": base, "f": e["name"], "t": self.type(e)}

    def x_BinaryOperator(self, e: Node) -> Node:
        sign = e["opcode"]
        if sign in ("=", ",", ".*", "->*", "<=>"):
            raise stop(e, f"{sign} is not supported inside an expression")
        a, b = (self.ex(x) for x in e["inner"])
        if sign in ("&&", "||"):
            return {"k": "and" if sign == "&&" else "or", "a": a, "b": b, "t": "bool"}
        if sign in ("==", "!=", "<", "<=", ">", ">="):
            return {"k": "cmp", "op": sign, "a": a, "b": b, "t": "bool"}
        return {"k": "bin", "op": sign, "a": a, "b": b, "t": self.type(e)}

    def x_UnaryOperator(self, e: Node) -> Node:
        kinds = {"-": "neg", "~": "inv", "!": "not", "+": None}
        if e["opcode"] not in kinds:
            raise stop(e, f"{e['opcode']} is not supported inside an expression")
        inner = self.ex(e["inner"][0])
        if e["opcode"] == "+":
            return inner
        if e["opcode"] == "-" and inner["k"] == "lit":
            if inner["t"] == "float":
                return {**inner, "v": inner["v"] ^ (1 << 63)}
            if MACHINE[inner["t"]][1]:
                return {**inner, "v": -inner["v"]}
        return {"k": kinds[e["opcode"]], "e": inner, "t": self.type(e)}

    def x_ConditionalOperator(self, e: Node) -> Node:
        t = self.type(e)
        c, a, b = e["inner"]
        return {"k": "cond", "c": self.ex(c), "a": self.ex(a, t), "b": self.ex(b, t), "t": t}

    def x_CXXRewrittenBinaryOperator(self, e: Node) -> Node:
        return self.ex(e["inner"][0])

    def x_CXXOperatorCallExpr(self, e: Node) -> Node:
        sign, args = self.operator(e), e["inner"][1:]
        base = self.bare(args[0])
        t = self.type(base, raw=True)
        if sign == "[]" and t and t[0] == "list":
            return {"k": "get", "e": self.ex(args[0]), "i": self.ex(args[1]), "kind": "ub", "t": t[1]}
        if sign == "[]" and t and t[0] == "dict":
            return {"k": "slot", "m": self.ex(args[0]), "key": self.ex(args[1]), "new": self.zero(t[2], e), "t": t[2]}
        if sign in ("*", "->") and len(args) == 1 and t and t[0] == "opt":
            return {"k": "unwrap", "e": self.ex(args[0]), "kind": "ub", "t": t[1]}
        if sign == "->" and t and t[0] == "found":
            return {"k": "entry", "it": self.ex(args[0]), "t": t}
        if sign in ("==", "!="):
            made = self.equal(e, args[0], args[1])
            return made if sign == "==" else {"k": "not", "e": made, "t": "bool"}
        if sign == "+" and self.type(e, raw=True) == "str":
            return {"k": "concat", "es": [self.ex(a) for a in args], "t": "str"}
        raise stop(e, f"{sign} is not supported here")

    def equal(self, e: Node, a: Node, b: Node) -> Node:
        sides = [self.bare(a), self.bare(b)]
        kinds = [self.type(s, raw=True) if s["kind"] != "StringLiteral" else "str" for s in sides]
        for x, y in ((0, 1), (1, 0)):
            if kinds[y] == "null" and kinds[x] and kinds[x][0] == "opt":
                return {"k": "isnull", "e": self.ex(sides[x]), "t": "bool"}
            end = sides[y]
            if end["kind"] == "CXXMemberCallExpr" and self.bare(end["inner"][0])["name"] in ("end", "cend"):
                m = self.same_map(self.ex(self.bare(end["inner"][0])["inner"][0]))
                found = self.ex(sides[x])
                if m == (self.finds.get(found.get("id", "")) if found["k"] == "var" else self.same_map(found["m"]) if found["k"] == "mapget" else None):
                    return {"k": "isnull", "e": found, "t": "bool"}
        if kinds == ["str", "str"]:
            return {"k": "same", "a": self.ex(sides[0]), "b": self.ex(sides[1]), "t": "bool"}
        raise stop(e, "== is supported for numbers, strings, std::nullopt, and an iterator against end() of its own map")

    def x_CXXMemberCallExpr(self, e: Node) -> Node:
        member = self.bare(e["inner"][0])
        name, args = member["name"], e["inner"][1:]
        base = self.ex(member["inner"][0])
        t = base["t"]
        at = {"line": e.get("line")}
        if t[0] in ("list", "dict"):
            size = {"k": "size", "e": base, "t": "u64", **at}
            if name == "size":
                return size
            if name == "empty":
                return {"k": "cmp", "op": "==", "a": size, "b": {"k": "lit", "t": "u64", "v": 0}, "t": "bool"}
        if t[0] == "list" and name == "at":
            return {"k": "get", "e": base, "i": self.ex(args[0]), "kind": "index", "t": t[1]}
        if t[0] == "list" and name in ("front", "back"):
            last = {"k": "bin", "op": "-", "a": {"k": "size", "e": base, "t": "u64", **at}, "b": {"k": "lit", "t": "u64", "v": 1}, "t": "u64", **at}
            return {"k": "get", "e": base, "i": {"k": "lit", "t": "u64", "v": 0} if name == "front" else last, "kind": "ub", "t": t[1]}
        if t[0] == "dict" and name in ("find", "contains", "count", "at"):
            key = self.ex(args[0])
            if name == "find":
                return {"k": "mapget", "m": base, "key": key, "t": ["opt", t[2]]}
            if name == "at":
                return {"k": "mapat", "m": base, "key": key, "kind": "index", "t": t[2]}
            has = {"k": "maphas", "m": base, "key": key, "t": "bool", **at}
            return has if name == "contains" else {"k": "cast", "e": has, "t": "u64"}
        if t[0] == "opt" and name in ("has_value", "operator bool"):
            return {"k": "not", "e": {"k": "isnull", "e": base, "t": "bool", **at}, "t": "bool"}
        if t[0] == "opt" and name == "value":
            return {"k": "unwrap", "e": base, "kind": "value", "t": t[1]}
        if t[0] == "opt" and name == "value_or":
            return {"k": "valueor", "e": base, "d": self.to(t[1], self.ex(args[0])), "t": t[1]}
        raise stop(e, f"calling {name} on {show_type(t)} is not supported")

    def x_CallExpr(self, e: Node) -> Node:
        name, own = self.callee(e)
        args = [self.ex(a) for a in e["inner"][1:]]
        t = self.type(e)
        if own:
            self.waiting.append(own)
            return {"k": "call", "n": own, "as": args, "t": t}
        if name in ("min", "max") and len(args) == 2:
            return {"k": "minmax", "op": name, "a": args[0], "b": args[1], "t": t}
        if name in ("abs", "fabs"):
            return {"k": "abs", "e": args[0], "t": t}
        if name in MATH and t == "float":
            return {"k": "math", "n": f"std::{name}", "as": [self.to("float", a) for a in args], "t": t}
        if name in ("make_pair", "make_tuple"):
            return {"k": "tuple", "es": args, "t": t}
        if name == "to_string":
            return {"k": "text", "e": args[0], "t": "str"}
        if name == "move":
            return {"k": "move", "e": args[0], "t": t}
        if name in ("max", "min", "lowest", "infinity", "quiet_NaN", "epsilon") and not args:
            return self.limit(e, name, t)
        raise stop(e, f"calling {name} is not supported")

    def limit(self, e: Node, name: str, t: Type) -> Node:
        """`std::numeric_limits<T>::max()` and the like."""
        start, end = span(e)
        if b"numeric_limits<" not in self.unit.texts.get(e.get("file", ""), b"")[start:end]:
            raise stop(e, f"calling {name} is not supported")
        if t == "float":
            value = {"max": 1.7976931348623157e308, "lowest": -1.7976931348623157e308, "min": 2.2250738585072014e-308, "infinity": float("inf"), "quiet_NaN": float("nan"), "epsilon": 2.0**-52}[name]
            return {"k": "lit", "t": t, "v": float_bits(value)}
        if t in MACHINE and name in ("max", "min", "lowest"):
            return {"k": "lit", "t": t, "v": limits(t)[name == "max"]}
        raise stop(e, f"numeric_limits {name} is not supported here")

    def construct(self, t: Type, args: list[Node], e: Node) -> Node:
        """`T(args)` for the types with a constructor."""
        at = {"line": e.get("line")}
        if not args:
            if t[0] == "rec":
                raise stop(e, f"write {t[1]}{{}} so that every field gets a value")
            return self.zero(t, e)
        if len(args) == 1 and args[0]["t"] == t:
            return args[0]
        if t[0] == "list" and args[0]["t"] == "u64" and len(args) <= 2:
            return {"k": "fill", "n": args[0], "x": args[1] if len(args) == 2 else self.zero(t[1], e), "t": t, **at}
        if t[0] == "opt" and len(args) == 1:
            if args[0]["t"] == "null":
                return {"k": "null", "t": t, **at}
            return {"k": "some", "e": self.to(t[1], args[0]), "t": t, **at}
        if t[0] == "tuple" and len(args) == len(t) - 1:
            return {"k": "tuple", "es": [self.to(p, a) for a, p in zip(args, t[1:], strict=True)], "t": t, **at}
        raise stop(e, f"this way of making a {show_type(t)} is not supported")

    def x_CXXConstructExpr(self, e: Node) -> Node:
        t = self.type(e)
        given = [a for a in e.get("inner", []) if a["kind"] != "CXXDefaultArgExpr"]
        if t[0] == "found":
            return self.ex(given[0])
        if t[0] == "list" and len(given) == 1 and self.bare(given[0])["kind"] == "CXXStdInitializerListExpr":
            listed = self.bare(self.bare(given[0])["inner"][0])
            return {"k": "listof", "es": [self.ex(x, t[1]) for x in listed.get("inner", [])], "t": t}
        if t[0] == "list" and len(given) == 2 and (whole := self.whole(given[0], given[1])) is not None:
            return self.ex(whole)
        return self.construct(t, [self.ex(a) for a in given], e)

    x_CXXTemporaryObjectExpr = x_CXXConstructExpr

    def x_InitListExpr(self, e: Node) -> Node:
        t = self.type(e)
        inner = e.get("inner", [])
        if t[0] == "rec":
            fields = self.structs[t[1]]
            values = []
            for i, (_, ft) in enumerate(fields):
                default = self.defaults[t[1]][i]
                x = inner[i]
                values.append(self.ex(default, ft) if x["kind"] == "CXXDefaultInitExpr" and default else self.ex(x, ft))
            return {"k": "new", "r": t[1], "as": values, "t": t}
        if len(inner) == 1 and isinstance(t, str):
            return self.ex(inner[0])
        return self.construct(t, [self.ex(x) for x in inner], e)
