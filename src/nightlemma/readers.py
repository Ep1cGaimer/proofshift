"""Finds functions whose code something reads, instead of only calling them.

A proof says that a new version gives the same values. That isn't enough when another tool looks at the code itself: PyTorch's TorchScript
compiles functions from their source, and a version with the same values can still tell it less. So such functions, and the ones they
call, are off limits.

This is a plain scan and not a proof. It starts from the readers in `READERS`, follows a function that is passed along through other
functions of the repo, and marks what ends up in a reader. It can miss: a reader that nobody listed, a function that is looked up by
name at run time or kept in an object, and code outside the repo. And it refuses rewrites that would have done no harm.
"""

from __future__ import annotations

import ast
import hashlib
import json
import tempfile
from collections.abc import Iterable, Iterator
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

# What reads the code of its first argument. "text" and "bytecode" readers look at that one function. "compiler" readers translate it and
# also the functions it calls.
READERS = {
    "inspect.getsource": "text", "inspect.getsourcelines": "text", "inspect.findsource": "text",
    "dis.dis": "bytecode", "dis.get_instructions": "bytecode", "dis.Bytecode": "bytecode",
    "torch.jit.script": "compiler", "torch.jit._script.script": "compiler", "torch.jit.script_if_tracing": "compiler", "torch.compile": "compiler",
    "numba.jit": "compiler", "numba.njit": "compiler", "numba.vectorize": "compiler", "numba.guvectorize": "compiler",
}  # fmt: skip
CACHE = Path.home() / ".cache" / "night-lemma" / "readers"
SAME = {"unwrap", "cast", "partial", "staticmethod", "classmethod", "wraps"}  # calls that give their function back, or something around it

Key = tuple[str, str]  # module and name. An outside function has the module "" and its full name.


@dataclass
class Handed:
    """One argument of one call: which parameters of the caller and which functions of the repo may be in it."""

    place: int | str
    params: set[str]
    functions: set[Key]
    unknown: bool


@dataclass
class Call:
    owner: Key | None  # the function that makes the call
    target: Key
    args: list[Handed]
    line: str
    factory: bool = False  # made as `@target(...)`: the function goes to what the call gives back


@dataclass
class File:
    name: str
    package: bool
    tree: ast.Module
    where: str
    functions: dict[str, ast.FunctionDef | ast.AsyncFunctionDef] = field(default_factory=dict)
    classes: dict[str, ast.ClassDef] = field(default_factory=dict)
    imports: dict[str, tuple[str, str | None]] = field(default_factory=dict)
    stars: list[str] = field(default_factory=list)
    same: dict[str, ast.expr] = field(default_factory=dict)


@dataclass
class Mark:
    """Why a function is off limits."""

    kind: str  # as in READERS
    way: str  # from the call to the reader
    line: str
    root: Key  # what is handed to the reader
    users: tuple[Key, ...] = ()  # who uses it, up to the root

    def __str__(self) -> str:
        what = "the bytecode" if self.kind == "bytecode" else "the code"
        read = f"{what} of {self.root[1]} is read by {self.way} at {self.line}"
        return f"{read}, and it calls this function" + (f" by way of {', '.join(u[1] for u in self.users[1:])}" if self.users[1:] else "") if self.users else read


def nodes_in(root: ast.AST) -> list[ast.AST]:
    """`ast.walk`, a few times as fast."""
    found = [root]
    for node in found:
        for key, value in node.__dict__.items():
            if isinstance(value, list):
                found += [v for v in value if isinstance(v, ast.AST)]
            elif isinstance(value, ast.AST) and key not in ("ctx", "op"):
                found.append(value)
    return found


def join(found: Iterable[tuple[set[str], set[Key], bool]]) -> tuple[set[str], set[Key], bool]:
    params: set[str] = set()
    functions: set[Key] = set()
    unknown = False
    for p, f, u in found:
        params |= p
        functions |= f
        unknown = unknown or u
    return params, functions, unknown


class Scan:
    def __init__(self, files: Iterable[tuple[str, bool, str, str]]) -> None:
        """`files` gives (module name, is it a package, text, name to show)."""
        self.files: dict[str, File] = {}
        for name, package, text, where in files:
            try:
                self.files[name] = self.read(name, package, ast.parse(text), where)
            except (SyntaxError, ValueError, RecursionError):
                continue
        self.calls: list[Call] = []
        self.uses: dict[Key, set[Key]] = {}  # the functions that a function or class calls or hands on
        self.known: dict[tuple[str, str], Any] = {}
        self.inner: dict[Key, set[str]] = {}  # the parameters of functions inside a function, for decorators that take arguments
        for file in self.files.values():
            self.look(file)
        self.readers = self.follow()
        self.marked, self.unknown = self.mark()

    # One file

    @staticmethod
    def imported(node: ast.Import | ast.ImportFrom, module: str, package: bool) -> Iterator[tuple[str, tuple[str, str | None]]]:
        if isinstance(node, ast.Import):
            for a in node.names:
                yield (a.asname, (a.name, None)) if a.asname else (a.name.split(".")[0], (a.name.split(".")[0], None))
            return
        base = module.split(".")
        if node.level:
            base = base[: len(base) - node.level + (1 if package else 0)]
            source = ".".join([*base, *([node.module] if node.module else [])])
        else:
            source = node.module or ""
        for a in node.names:
            yield a.asname or a.name, (source, a.name)

    def read(self, name: str, package: bool, tree: ast.Module, where: str) -> File:
        file = File(name, package, tree, where)
        todo: list[ast.stmt] = list(tree.body)
        while todo:
            node = todo.pop(0)
            if isinstance(node, ast.FunctionDef | ast.AsyncFunctionDef):
                file.functions[node.name] = node
            elif isinstance(node, ast.ClassDef):
                file.classes[node.name] = node
            elif isinstance(node, ast.Import | ast.ImportFrom):
                for local, source in self.imported(node, name, package):
                    if local == "*":
                        file.stars.append(source[0])
                    else:
                        file.imports[local] = source
            elif isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and isinstance(node.value, ast.Name | ast.Attribute):
                file.same[node.targets[0].id] = node.value
            elif isinstance(node, ast.If | ast.Try | ast.With):
                todo += [*node.body, *getattr(node, "orelse", []), *(s for h in getattr(node, "handlers", []) for s in h.body)]
        return file

    # What a name means

    def name(self, module: str, name: str, depth: int = 0) -> Any:
        """("function" or "class" or "module" or "outside", ...) or None."""
        if (module, name) in self.known:
            return self.known[module, name]
        found = self.search(module, name, depth)
        if depth == 0:
            self.known[module, name] = found
        return found

    def search(self, module: str, name: str, depth: int) -> Any:
        file = self.files.get(module)
        if file is None or depth > 12:
            return None
        if name in file.functions:
            return "function", (module, name)
        if name in file.classes:
            return "class", (module, name)
        if name in file.imports:
            return self.source(*file.imports[name], depth + 1)
        if name in file.same:
            return self.dotted(module, file.same[name], {}, depth + 1)
        for star in file.stars:
            found = self.name(star, name, depth + 1) if star in self.files else None
            if found:
                return found
        return ("module", f"{module}.{name}") if f"{module}.{name}" in self.files else None

    def source(self, module: str, name: str | None, depth: int) -> Any:
        if name is None:
            return ("module", module) if module in self.files else ("outside", module)
        full = f"{module}.{name}"
        found = self.name(module, name, depth) if module in self.files else None
        if found:
            return found
        return ("module", full) if full in self.files else ("outside", full)

    def dotted(self, module: str, node: ast.expr, local: dict[str, tuple[str, str | None]], depth: int = 0) -> Any:
        """What `a` or `a.b.c` means in a file."""
        if isinstance(node, ast.Name):
            return self.source(*local[node.id], depth) if node.id in local else self.name(module, node.id, depth)
        if not isinstance(node, ast.Attribute):
            return None
        base = self.dotted(module, node.value, local, depth)
        if base is None:
            return None
        if base[0] == "module":
            return self.source(base[1], node.attr, depth + 1)
        return ("outside", f"{base[1]}.{node.attr}") if base[0] == "outside" else None

    @staticmethod
    def key(found: Any) -> Key | None:
        if found is None or found[0] == "module":
            return None
        return ("", found[1]) if found[0] == "outside" else found[1]

    # Who calls whom, and with what

    def look(self, file: File) -> None:
        inside: set[int] = set()
        for group in (file.functions, file.classes):
            for name, node in group.items():
                nodes = nodes_in(node)
                self.scope(file, (file.name, name), node, nodes)
                inside |= {id(n) for n in nodes}
        self.scope(file, None, file.tree, [n for n in nodes_in(file.tree) if id(n) not in inside])

    def scope(self, file: File, owner: Key | None, root: ast.AST, nodes: list[ast.AST]) -> None:
        local: dict[str, tuple[str, str | None]] = {}
        params: set[str] = set()
        given: dict[str, list[ast.expr]] = {}
        nested: set[str] = set()
        for n in nodes:
            if owner is not None and isinstance(n, ast.Import | ast.ImportFrom):
                local |= dict(self.imported(n, file.name, file.package))
            elif isinstance(n, ast.FunctionDef | ast.AsyncFunctionDef | ast.Lambda):
                names = {a.arg for a in (*n.args.posonlyargs, *n.args.args, *n.args.kwonlyargs)}
                params |= names
                if n is not root:
                    nested |= names
            elif isinstance(n, ast.Assign):
                for target in n.targets:
                    if isinstance(target, ast.Name):
                        given.setdefault(target.id, []).append(n.value)
                    elif isinstance(target, ast.Tuple | ast.List):
                        for t in target.elts:
                            if isinstance(t, ast.Name):
                                given.setdefault(t.id, []).append(n.value)
            elif isinstance(n, ast.NamedExpr | ast.AnnAssign) and isinstance(n.target, ast.Name) and n.value is not None:
                given.setdefault(n.target.id, []).append(n.value)
            elif isinstance(n, ast.For | ast.comprehension):
                for t in nodes_in(n.target):
                    if isinstance(t, ast.Name):
                        given.setdefault(t.id, []).append(n.iter)
        if owner is not None:
            self.inner[owner] = nested

        def parts(e: ast.expr, seen: frozenset[str]) -> tuple[set[str], set[Key], bool]:
            """The parameters and functions that may be this value or in it, and whether something can't be told."""
            if isinstance(e, ast.Name):
                if e.id in params:
                    return {e.id}, set(), False
                if e.id in given and e.id not in seen:
                    return join(parts(v, seen | {e.id}) for v in given[e.id])
            if isinstance(e, ast.Name | ast.Attribute):
                found = self.dotted(file.name, e, local)
                if found and found[0] in ("function", "class"):
                    return set(), {found[1]}, False
                if isinstance(e, ast.Attribute) and found is None:  # f.__code__, module.forward
                    return parts(e.value, seen)
                return set(), set(), found is None or found[0] == "outside"
            if isinstance(e, ast.List | ast.Tuple | ast.Set):
                return join(parts(x, seen) for x in e.elts)
            if isinstance(e, ast.Dict):
                return join(parts(x, seen) for x in [*e.values, *(k for k in e.keys if k)] if not isinstance(x, ast.Constant))
            if isinstance(e, ast.IfExp):
                return join(parts(x, seen) for x in (e.body, e.orelse))
            if isinstance(e, ast.BoolOp):
                return join(parts(x, seen) for x in e.values)
            if isinstance(e, ast.Starred | ast.Subscript):
                return parts(e.value, seen)
            if isinstance(e, ast.Call):
                called = e.func.attr if isinstance(e.func, ast.Attribute) else e.func.id if isinstance(e.func, ast.Name) else ""
                if called in SAME and e.args:
                    return join(parts(x, seen) for x in e.args)
                if called in ("items", "values", "keys") and isinstance(e.func, ast.Attribute):
                    return parts(e.func.value, seen)
                return set(), set(), True
            return set(), set(), not isinstance(e, ast.Constant)

        def note(target: Key, args: list[tuple[int | str, ast.expr]], line: int, factory: bool = False) -> None:
            handed = [Handed(place, *parts(e, frozenset())) for place, e in args]
            self.calls.append(Call(owner, target, handed, f"{file.where}:{line}", factory))

        for n in nodes:
            if isinstance(n, ast.Call):
                target = self.key(self.dotted(file.name, n.func, local))
                if target:
                    note(target, [*enumerate(n.args), *((k.arg, k.value) for k in n.keywords if k.arg)], n.lineno)
                elif isinstance(n.func, ast.Call):  # reader(...)(function)
                    target = self.key(self.dotted(file.name, n.func.func, local))
                    if target:
                        note(target, list(enumerate(n.args)), n.lineno, True)
            if isinstance(n, ast.Name | ast.Attribute) and owner is not None:
                found = self.dotted(file.name, n, local)
                if found and found[0] == "function" and found[1] != owner:
                    self.uses.setdefault(owner, set()).add(found[1])
        for n in [root, *nodes] if isinstance(root, ast.FunctionDef | ast.AsyncFunctionDef | ast.ClassDef) else []:
            for d in getattr(n, "decorator_list", []):
                target = self.key(self.dotted(file.name, d.func if isinstance(d, ast.Call) else d, local))
                if target and owner:
                    self.calls.append(Call(None, target, [Handed(0, set(), {owner}, False)], f"{file.where}:{d.lineno}", isinstance(d, ast.Call)))

    # From the readers outwards

    def place(self, target: Key, place: int | str) -> str | int:
        """An argument by the name of the parameter it goes to."""
        if isinstance(place, str) or target[0] == "":
            return place
        node = self.files[target[0]].functions.get(target[1])
        names = [a.arg for a in (*node.args.posonlyargs, *node.args.args)] if node else []
        return names[place] if -len(names) <= place < len(names) else place

    def follow(self) -> dict[Key, dict[int | str, tuple[str, str]]]:
        """For each function that reads code or passes it on to a reader: which parameters, the kind, and the way there."""
        readers: dict[Key, dict[int | str, tuple[str, str]]] = {}
        for full, kind in READERS.items():
            readers["", full] = {0: (kind, full)}
            module, _, name = full.rpartition(".")
            found = self.key(self.name(module, name)) if module in self.files else None
            if found and found[0]:
                node = self.files[found[0]].functions.get(found[1])
                first = node.args.args[0].arg if node and node.args.args else 0
                readers[found] = {first: (kind, full)}
        known = set(readers)
        changed = True
        while changed:
            changed = False
            for call in self.calls:
                if call.owner is None or call.owner in known or call.target not in readers or call.owner[1] in self.files[call.owner[0]].classes:
                    continue
                for arg in call.args:
                    way = self.reads(readers, call, arg)
                    for p in arg.params if way else ():
                        mine = readers.setdefault(call.owner, {})
                        if p not in mine:
                            mine[p] = (way[0], f"{call.owner[1]} > {way[1]}")
                            changed = True
        return readers

    def reads(self, readers: dict[Key, dict[int | str, tuple[str, str]]], call: Call, arg: Handed) -> tuple[str, str] | None:
        found = readers.get(call.target)
        if not found:
            return None
        if call.factory:  # the function goes to a function inside the target, or to an outside tool that takes settings first
            inside = self.inner.get(call.target, set())
            return next((w for p, w in found.items() if p in inside or call.target[0] == ""), None)
        return found.get(self.place(call.target, arg.place))

    def mark(self) -> tuple[dict[Key, Mark], list[str]]:
        """What is read, then what those functions call, where a compiler reads them. And the calls where the scan can't tell what is read."""
        marked: dict[Key, Mark] = {}
        unknown = set()
        for call in self.calls:
            for arg in call.args:
                way = self.reads(self.readers, call, arg)
                if way is None:
                    continue
                for f in sorted(arg.functions):
                    marked.setdefault(f, Mark(way[0], way[1], call.line, f))
                if arg.unknown:
                    unknown.add(f"{call.line} {way[1]}")
        todo = sorted(marked)
        while todo:
            user = todo.pop(0)
            if marked[user].kind != "compiler":
                continue
            for used in sorted(self.uses.get(user, ())):
                if used not in marked:
                    m = marked[user]
                    marked[used] = Mark(m.kind, m.way, m.line, m.root, (*m.users, user))
                    todo.append(used)
        return marked, sorted(unknown)

    def why(self, module: str, name: str) -> str | None:
        found = self.marked.get((module, name))
        return str(found) if found else None


def python_files(root: Path, folder: str = ".") -> list[tuple[str, bool, str, str]]:
    found = []
    for path in sorted((root / folder).rglob("*.py")):
        parts = path.relative_to(root).with_suffix("").parts
        package = parts[-1] == "__init__"
        found.append((".".join(parts[:-1] if package else parts), package, path.read_text(errors="replace"), str(path.relative_to(root))))
    return found


def off_limits(files: list[tuple[str, bool, str, str]], cache: Path = CACHE) -> dict[str, Any]:
    """{"marked": {"module:function": why}, "unknown": [calls that nobody can follow]}. Kept on disk, because a big repo takes a while."""
    digest = hashlib.sha256(Path(__file__).read_bytes())
    for part in (p for f in files for p in f):
        digest.update(repr(part).encode())
    file = cache / f"{digest.hexdigest()[:32]}.json"
    if file.exists():
        return json.loads(file.read_text())
    scan = Scan(files)
    result = {"marked": {f"{m}:{n}": str(why) for (m, n), why in sorted(scan.marked.items())}, "unknown": scan.unknown}
    cache.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", dir=cache, delete=False) as part:
        json.dump(result, part, indent=1)
    Path(part.name).replace(file)
    return result
