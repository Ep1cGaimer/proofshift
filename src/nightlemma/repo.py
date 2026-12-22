"""A big repo as a project. Its code has few type hints that fit, so the types come from the repo's own tests.

`bench/big/watch_types.py` notes what every module-level function was given and what it gave back. This file joins those notes
into types, finds what a name means across files, and offers the same interface as `Project`. The theorem then covers every
input of those types, not only the ones the tests used. A function that was ever given something else is left alone.
"""

from __future__ import annotations

import ast
import fcntl
import json
import os
import random
import re
import subprocess
import sys
from collections.abc import Callable
from functools import cached_property
from pathlib import Path
from typing import Any

from .adapters.python import INTEGERS, UNKNOWN, Externs, Origins, Program, key_type
from .codec import decode, encode
from .ir import Expr, Type, Unsupported, lit
from .project import Runner, WorkerError, _builtin
from .readers import off_limits, python_files
from .values import Failed

EMPTY = "nothing"
SAMPLES = 150
sys.set_int_max_str_digits(0)  # SymPy's tests use numbers with thousands of digits
DOMAINS: dict[str, Expr] = {"ZZ": INTEGERS, **{n: {"k": "lit", "t": "domain", "v": n} for n in ("QQ", "RR", "CC", "EX", "ZZ_I", "QQ_I")}}


# Types as the watcher writes them.


def parse(text: str) -> Type:
    """`list[int | tuple[int, str]]` as a type. An empty list has the item type "nothing"."""
    tokens = re.findall(r"\w+|[\[\],|?]", text)
    at = 0

    def union(stop: str) -> Type:
        nonlocal at
        if tokens[at] in stop:
            return EMPTY
        found = one()
        while at < len(tokens) and tokens[at] == "|":
            at += 1
            found = join(found, one())
        return found

    def one() -> Type:
        nonlocal at
        name = tokens[at]
        at += 1
        if name == "?":
            raise Unsupported("the tests pass values that are not plain")
        if name == "None":
            return ["opt", EMPTY]
        if name in ("bytes", "bytearray"):
            return ["seq" if name == "bytes" else "list", "u8"]
        if name not in ("list", "tuple", "dict"):
            return name
        at += 1
        parts: list[Type] = []
        while tokens[at] != "]":
            if tokens[at] == ",":
                at += 1
                continue
            parts.append(union("],"))
        if name == "dict" and tokens[at - 1] == ",":
            parts.append(EMPTY)
        at += 1
        if name == "list":
            return ["list", parts[0] if parts else EMPTY]
        if name == "dict":
            return ["dict", *(parts or [EMPTY]), *([EMPTY] if len(parts) < 2 else [])]
        return ["tuple", *parts]

    return union("")


def join(a: Type, b: Type) -> Type:
    """The type that fits both."""
    if a == b or b == EMPTY:
        return a
    if a == EMPTY:
        return b
    if a[0] == "opt" or b[0] == "opt":
        return ["opt", join(a[1] if a[0] == "opt" else a, b[1] if b[0] == "opt" else b)]
    if isinstance(a, list) and isinstance(b, list):
        if {a[0], b[0]} <= {"tuple", "seq"}:
            if a[0] == b[0] == "tuple" and len(a) == len(b) and len(a) > 1:
                return ["tuple", *(join(x, y) for x, y in zip(a[1:], b[1:], strict=True))]
            item: Type = EMPTY
            for part in (*a[1:], *b[1:]):
                item = join(item, part)
            return ["seq", item]
        if a[0] == b[0] and len(a) == len(b):
            return [a[0], *(join(x, y) for x, y in zip(a[1:], b[1:], strict=True))]
    raise Unsupported(f"the tests mix types: {a} and {b}")


def settle(t: Type) -> Type:
    """Turn a joined type into a usable one: no holes, and tuples of length 0 or 1 count as any length."""
    if isinstance(t, str):
        if t == EMPTY:
            raise Unsupported("the tests never show what is in this list or optional value")
        return t
    if t[0] == "tuple" and len(t) < 3:
        return ["seq", settle(t[1] if len(t) == 2 else EMPTY)]
    made = [t[0], *(settle(part) for part in t[1:])]
    if t[0] == "dict" and not key_type(made[1]):
        raise Unsupported("dictionary keys must be int, str, bool or a tuple of those")
    return made


class Module:
    """One source file: its functions, its imports and its plain constants."""

    def __init__(self, name: str, text: str, package: bool) -> None:
        self.name = name
        self.text = text
        self.functions: dict[str, ast.FunctionDef] = {}
        self.imports: dict[str, tuple[str, str]] = {}
        self.classes: dict[str, ast.ClassDef] = {}
        self.constants: dict[str, ast.expr] = {}
        tree = ast.parse(text)
        bound: dict[str, int] = {}
        for node in ast.walk(tree):
            if isinstance(node, ast.Global):
                bound |= {n: 9 for n in node.names}
        for node in tree.body:
            if isinstance(node, ast.FunctionDef):
                self.functions[node.name] = node
                bound[node.name] = bound.get(node.name, 0) + 1
            elif isinstance(node, ast.ClassDef):
                self.classes[node.name] = node
                bound[node.name] = bound.get(node.name, 0) + 1
            elif isinstance(node, ast.ImportFrom):
                self.imports |= from_import(node, name, package)
            else:
                for n in ast.walk(node):
                    if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store):
                        bound[n.id] = bound.get(n.id, 0) + 1
                if isinstance(node, ast.Assign | ast.AnnAssign) and node.value is not None:
                    target = node.targets[0] if isinstance(node, ast.Assign) else node.target
                    if isinstance(target, ast.Name):
                        self.constants[target.id] = node.value
        # A name that is set twice at module level could mean either, so it means nothing here.
        self.twice = {n for n, count in bound.items() if count > 1}


def from_import(node: ast.ImportFrom, module: str, package: bool) -> dict[str, tuple[str, str]]:
    base = module.split(".")
    if node.level:
        base = base[: len(base) - node.level + (1 if package else 0)]
        source = ".".join([*base, *([node.module] if node.module else [])])
    else:
        source = node.module or ""
    return {a.asname or a.name: (source, a.name) for a in node.names if a.name != "*"}


class Notes:
    """What the repo's tests passed to each function."""

    def __init__(self, folder: Path) -> None:
        self.rows: dict[tuple[str, str], dict[str, Any]] = {}
        for file in sorted(folder.glob("types-*.json")):
            for row in json.loads(file.read_text()):
                kept = self.rows.setdefault((row["file"], row["name"]), {**row, "shapes": {}, "returns": [], "samples": [], "calls": 0})
                for shape, count in row["shapes"].items():
                    if not shape.startswith("["):  # a test had replaced json.dumps while the watcher ran
                        shape = json.dumps(["?"] * len(row["names"]))
                    kept["shapes"][shape] = kept["shapes"].get(shape, 0) + count
                kept["returns"] += [r for r in row["returns"] if r not in kept["returns"]]
                kept["samples"] += [s for s in row["samples"] if s not in kept["samples"]]
                kept["calls"] += row["calls"]

    def signature(self, file: str, name: str) -> tuple[list[list[Any]], Type]:
        row = self.rows.get((file, name))
        if row is None:
            raise Unsupported("the repo's tests never call this function")
        kinds: list[Type] = [EMPTY] * len(row["names"])
        shapes = [json.loads(s) for s in row["shapes"]]
        ring = self.ring(file, name)
        if ring is not None:
            shapes = [s for s in shapes if s[row["names"].index(ring)] == "ZZ"]
        for shape in shapes:
            kinds = [join(k, parse(s)) for k, s in zip(kinds, shape, strict=True)]
        if ring is not None:
            return [[n, "ZZ" if n == ring else k] for n, k in zip(row["names"], kinds, strict=True)], UNKNOWN
        result: Type = EMPTY
        for text in row["returns"]:
            result = join(result, parse(text))
        return [[n, k] for n, k in zip(row["names"], kinds, strict=True)], result

    def ring(self, file: str, name: str) -> str | None:
        """The parameter that is SymPy's ring of integers in some calls and another domain in others.
        Such a function is handled for the integers only, and every other domain keeps the original code."""
        row = self.rows[(file, name)]
        shapes = [json.loads(s) for s in row["shapes"]]
        for i, n in enumerate(row["names"]):
            kinds = {s[i] for s in shapes}
            if "ZZ" in kinds and "?" in kinds:
                return n
        return None

    def share(self, file: str, name: str) -> float:
        """How many of the watched calls the theorem covers."""
        row, ring = self.rows[(file, name)], self.ring(file, name)
        if ring is None:
            return 1.0
        at = row["names"].index(ring)
        return sum(c for s, c in row["shapes"].items() if json.loads(s)[at] == "ZZ") / sum(row["shapes"].values())


class RepoProgram(Program):
    """The parts of the repo that one function can see, read as they are needed. `override` replaces the text of one module."""

    def __init__(self, repo: Repo, module: str, override: str | None) -> None:
        super().__init__([], repo.externs)
        self.repo = repo
        self.modules: dict[str, Module] = {}
        if override is not None:
            self.modules[module] = Module(module, override, repo.is_package(module))
        self.home: dict[str, str] = {}
        self.asked: dict[str, tuple[list[list[Any]], Type]] = {}
        self.special: dict[tuple[str, str], str] = {}
        self.equal = Externs(repo.equal)

    def module(self, name: str) -> Module | None:
        if name not in self.modules:
            found = self.repo.module(name)
            if found is None:
                return None
            self.modules[name] = found
        return self.modules[name]

    def locate(self, module: str, name: str, depth: int = 0) -> tuple[Module, str] | None:
        """The file that defines a name, following imports."""
        here = self.module(module)
        if here is None or depth > 6 or name in here.twice:
            return None
        if name in here.functions or name in here.classes or name in here.constants:
            return here, name
        if name in here.imports:
            source, original = here.imports[name]
            return self.locate(source, original, depth + 1)
        return None

    def add(self, module: Module, name: str) -> str:
        key = name
        while key in self.functions and self.home[key] != module.name:
            key += "_"
        self.functions[key] = module.functions[name]
        self.home[key] = module.name
        return key

    def find(self, owner: str, name: str) -> str | None:
        found = self.locate(self.home[owner], name)
        if found is None:
            local = self.local_import(owner, name)
            found = self.locate(*local) if local else None
        return self.add(*found) if found and name_in(found, "functions") else None

    def local_import(self, owner: str, name: str) -> tuple[str, str] | None:
        """`from x import name` inside a function."""
        for node in ast.walk(self.functions[owner]):
            if isinstance(node, ast.ImportFrom):
                made = from_import(node, self.home[owner], self.repo.is_package(self.home[owner]))
                if name in made:
                    return made[name]
        return None

    def constant(self, owner: str, name: str) -> Expr | None:
        found = self.locate(self.home[owner], name)
        if found is None:
            local = self.local_import(owner, name)
            found = self.locate(*local) if local else None
            if local and local[0] == "sympy.polys.domains":
                return DOMAINS.get(local[1])
        here = self.module(self.home[owner])
        assert here is not None
        if here.imports.get(name, ("",))[0] == "sympy.polys.domains":
            return DOMAINS.get(here.imports[name][1])
        if here.imports.get(name) in self.repo.fixed:
            return lit(self.repo.fixed[here.imports[name]])
        if found and name_in(found, "constants"):
            value = found[0].constants[found[1]]
            if isinstance(value, ast.Constant) and isinstance(value.value, bool | int | float | str):
                return lit(value.value)
        return None

    keeps_warnings = False

    def warned_from(self, module: str, name: str) -> bool:
        here = self.module(module)
        return here is not None and here.imports.get(name) in self.repo.warnings

    def warns(self, owner: str, name: str) -> str | None:
        return self.home[owner] if self.warned_from(self.home[owner], name) else None

    def exception(self, owner: str, name: str) -> str | None:
        known = super().exception(owner, name)
        if known:
            return known
        if name in ("NotImplementedError", "TypeError", "RuntimeError", "AssertionError"):
            return f"other:{name}"
        found = self.locate(self.home[owner], name)
        if not (found and name_in(found, "classes")):
            return None
        # The worker names an error by its class unless it is one of the four kinds, so a class below one of those is left out.
        seen = self.bases(found[0], found[1])
        return f"other:{found[1]}" if seen is not None and not seen & {"ZeroDivisionError", "KeyError", "IndexError", "ValueError", "OverflowError", "LookupError", "ArithmeticError"} else None

    def bases(self, module: Module, name: str) -> set[str] | None:
        node = module.classes[name]
        if any(isinstance(n, ast.FunctionDef) and n.name in ("__new__", "__init_subclass__") for n in node.body):
            return None
        names: set[str] = set()
        for base in node.bases:
            if not isinstance(base, ast.Name):
                return None
            found = self.locate(module.name, base.id)
            if found and name_in(found, "classes"):
                more = self.bases(*found)
                if more is None:
                    return None
                names |= more | {base.id}
            elif base.id in ("Exception", "RuntimeError", "NotImplementedError", "TypeError"):
                names.add(base.id)
            else:
                return names | {base.id} if base.id in ("ValueError", "KeyError", "IndexError", "ZeroDivisionError") else None
        return names

    def instance(self, key: str, given: Any) -> str:
        if key in self.asked:
            return key
        try:
            self.signature(key)
            return key
        except Unsupported:
            pass
        kinds = [[n, settle(t)] for n, t in given()]
        found = self.special.setdefault((key, json.dumps(kinds)), f"{key}_for{len(self.special)}")
        self.functions[found], self.home[found], self.asked[found] = self.functions[key], self.home[key], (kinds, UNKNOWN)
        return found

    def plainer(self, node: ast.expr) -> tuple[ast.expr, Type] | None:
        found = self.equal.find(node)
        return (found[1][0], found[0]["args"][0]) if found else None

    def signature(self, key: str) -> tuple[list[list[Any]], Type]:
        if key in self.asked:
            return self.asked[key]
        node, home = self.functions[key], self.home[key]
        params, result = self.repo.types(home, node, self)
        return params, result

    def type_of(self, node: ast.expr | None) -> Type:
        """A hint, with the repo's own names for plain types."""
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            return self.type_of(ast.parse(node.value, mode="eval").body)
        if isinstance(node, ast.Name) and node.id in self.repo.names:
            return self.repo.names[node.id]
        if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Name) and isinstance(self.repo.names.get(node.value.id), str):
            name = self.repo.names[node.value.id]
            return [name, self.type_of(node.slice)] if name in ("list", "seq") else name
        if isinstance(node, ast.Subscript) and ast.unparse(node.value) in ("tuple", "Tuple"):
            parts = node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
            if len(parts) == 2 and isinstance(parts[1], ast.Constant) and parts[1].value is Ellipsis:
                return ["seq", self.type_of(parts[0])]
        if isinstance(node, ast.Subscript) and ast.unparse(node.value) == "List":
            return ["list", self.type_of(node.slice)]
        return super().type_of(node)


def name_in(found: tuple[Module, str], kind: str) -> bool:
    return found[1] in getattr(found[0], kind)


class Repo:
    """The interface of `Project`, for a package of any size. Function names look like `pkg.module:function`."""

    def __init__(self, root: Path, package: str, notes: Path, *, names: dict[str, str] | None = None, externs: list[dict[str, Any]] | None = None, equal: list[dict[str, Any]] | None = None, space: dict[str, str] | None = None, fixed: dict[tuple[str, str], Any] | None = None, python: str | None = None, tests: dict[str, list[str]] | None = None, known_failures: list[str] | None = None, extra_path: list[str] | None = None, warnings: set[tuple[str, str]] | None = None, given: dict[str, dict[str, list[int]]] | None = None) -> None:
        self.root = root.resolve()
        self.package = package
        self.notes = Notes(notes)
        self.names = names or {}
        self.externs = externs or []
        self.cache: dict[str, Module | None] = {}
        self.python = python or sys.executable
        self.test_tree = self.root  # the copy that a change is tried in
        self.tests = tests or {}
        self.known_failures = known_failures or []
        self.extra_path = extra_path or []
        self.off_limits: dict[str, str] | None = None
        self.structs: dict[str, list[tuple[str, Type, None]]] = {}  # objects that an outside function gives, with the fields that count
        self.warnings = warnings or set()  # functions that only write to the log, as (module, name)
        self.given = given or {}  # {target: {parameter: values}}: the theorem only speaks of calls with these values
        self.more: dict[str, Callable[[], list[list[Any]]]] = {}  # more inputs for a target than the repo's tests have
        self.timed: dict[str, Callable[[], list[list[Any]]]] = {}  # what to time it on, when the tests' own inputs are too small
        self.grids: dict[str, Callable[[], list[list[Any]]]] = {}  # the points for the check on every front, instead of the ones made by code
        self.typed_by: Repo | None = None  # the code to take a target's types from, when this tree holds changes nobody can model
        self.test_home: Path | None = None  # where the tests are, when that isn't the tree itself
        self.test_flags: list[str] = []
        self.config: dict[str, Any] = {"targets": []}
        self.targets: dict[str, dict[str, Any]] = {}
        self.equal = equal or []
        self.space = space or {}
        self.fixed = fixed or {}

    # Files

    def path(self, module: str) -> Path | None:
        base = self.root / Path(*module.split("."))
        return next((p for p in (base.with_suffix(".py"), base / "__init__.py") if p.exists()), None)

    def is_package(self, module: str) -> bool:
        path = self.path(module)
        return path is not None and path.name == "__init__.py"

    def module(self, name: str) -> Module | None:
        if name not in self.cache:
            path = self.path(name) if name.split(".")[0] == self.package else None
            self.cache[name] = Module(name, path.read_text(), path.name == "__init__.py") if path else None
        return self.cache[name]

    def module_name(self, path: Path) -> str:
        parts = path.relative_to(self.root).with_suffix("").parts
        return ".".join(parts[:-1] if parts[-1] == "__init__" else parts)

    # Types

    def types(self, module: str, node: ast.FunctionDef, program: RepoProgram) -> tuple[list[list[Any]], Type]:
        path = self.path(module)
        assert path is not None
        file = str(path.relative_to(self.root / self.package))
        hints = {p.arg: p.annotation for p in node.args.args}
        if (file, node.name) in self.notes.rows and self.notes.rows[(file, node.name)]["names"] == list(hints):
            params, result = self.notes.signature(file, node.name)
        elif program.modules.get(module) is not self.cache.get(module) and (file, node.name) not in self.notes.rows:
            params, result = [[n, EMPTY] for n in hints], EMPTY  # a helper that came with a rewrite
        elif (file, node.name) in self.notes.rows:
            raise Unsupported(f"the tests ran a different version of {node.name}")
        else:
            params, result = self.notes.signature(file, node.name)
        if result == UNKNOWN and node.returns is not None:
            try:
                result = settle(program.type_of(node.returns))
            except Unsupported:
                result = UNKNOWN
        given = UNKNOWN if result == UNKNOWN or (result == EMPTY and node.returns is None) else self.fill(result, node.returns, program)
        return [[n, self.fill(t, hints[n], program)] for n, t in params], given

    @staticmethod
    def fill(seen: Type, hint: ast.expr | None, program: RepoProgram) -> Type:
        """What the tests showed, with the hint filling in what they never showed."""
        if hint is not None:
            try:
                said = program.type_of(hint)
                both = join(seen, said)
                if both == said:
                    return settle(said)
            except Unsupported:
                pass
        return settle(seen)

    # Targets

    def add_target(self, name: str) -> None:
        """`name` is `pkg.module:function`; the short form is used as the target's name everywhere else."""
        module, function = name.split(":")
        path = self.path(module)
        assert path is not None
        self.targets[function] = {"name": function, "module": module, "language": "python", "file": str(path.relative_to(self.root)), "origin": module}

    def language(self, target: str) -> dict[str, Any]:
        return {"root": ".", "files": [self.targets[target]["file"]]}

    def sources(self, target: str, text: str | None = None) -> list[dict[str, str]]:
        file = self.targets[target]["file"]
        return [{"name": file, "text": text if text is not None else (self.root / file).read_text()}]

    def translate(self, target: str, text: str | None = None) -> dict[str, Any]:
        module = self.targets[target]["module"]
        if self.typed_by is not None and text is None:
            return self.typed_by.translate(target)
        try:
            program = RepoProgram(self, module, text)
            here = program.module(module)
        except SyntaxError as error:
            raise Unsupported(f"syntax error: {error}") from error
        assert here is not None
        if target not in here.functions or target in here.twice:
            raise Unsupported(f"{target} is not defined once in this file")
        program.structs = dict(self.structs)
        found = self.module(module)
        before = found.functions.get(target) if found else None
        called = {n.func.id for n in ast.walk(before) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)} if before else set()
        said = sorted(n for n in called if program.warned_from(module, n))
        program.keeps_warnings = bool(said)
        made = program.translate(program.add(here, target))
        made |= {"warnings": said, "given": self.given.get(target)}
        self.last = (program, made)
        return made

    def passes_through(self, target: str, text: str | None) -> set[str]:
        self.translate(target, text)
        program, made = self.last
        return Origins(program, made).function(target)

    def read_by(self, target: str) -> str | None:
        """What reads this function's code, instead of only calling it. See readers.py."""
        if self.off_limits is None:
            self.off_limits = off_limits(python_files(self.root, self.package))["marked"]
        return self.off_limits.get(f"{self.targets[target]['module']}:{target}")

    def runner(self, target: str, work: Path) -> RepoRunner:
        return RepoRunner(self, target, work)

    def own_tests(self, target: str, text: str) -> str | None:
        """Put the change into the tree and run the test file that belongs to this module. The change stays only when they pass."""
        path = self.test_tree / self.targets[target]["file"]
        files = self.test_files(target)
        if not files:
            return None  # without a name, pytest would run everything
        with (self.test_tree / ".lock").open("w") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            return self.try_tests(path, files, text)

    def try_tests(self, path: Path, files: list[str], text: str) -> str | None:
        before = path.read_text()
        path.write_text(text)
        skip = [f"--deselect={t}" for t in self.known_failures if t.split("::")[0] in files]
        command = [self.python, "-m", "pytest", "-x", "-q", "-p", "no:cacheprovider", "--no-header", *self.test_flags, *skip, *files]
        env = {**{k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "LANG", "TMPDIR")}, "PYTHONPATH": os.pathsep.join([str(self.test_tree), *self.extra_path]), "PYTHONDONTWRITEBYTECODE": "1", "OMP_NUM_THREADS": "1"}
        try:
            run = subprocess.run(command, cwd=self.test_home or self.test_tree, env=env, capture_output=True, text=True, timeout=900, check=False)  # noqa: S603
            trouble = None if run.returncode in (0, 5) else run.stdout[-1800:]
        except subprocess.TimeoutExpired:
            trouble = "the repo's own tests ran for more than 15 minutes"
        path.write_text(before)
        return trouble

    def test_files(self, target: str) -> list[str]:
        """tests/test_NAME.py next to the module, or the files the setup names."""
        named = self.tests.get(self.targets[target]["module"])
        if named is not None:
            return named
        path = Path(self.targets[target]["file"])
        guess = path.parent / "tests" / f"test_{path.stem.lstrip('_')}.py"
        return [str(guess)] if (self.root / guess).exists() else []

    def original(self, target: str) -> str:
        here = self.module(self.targets[target]["module"])
        assert here is not None
        return ast.get_source_segment(here.text, here.functions[target]) or ""

    def splice(self, target: str, rewrite: str, text: str | None = None) -> str:
        """The target's file with the rewrite in it. The docstring stays, and only new functions may come along."""
        file = text if text is not None else (self.root / self.targets[target]["file"]).read_text()
        here = Module(self.targets[target]["module"], file, False)
        try:
            added = ast.parse(rewrite).body
        except SyntaxError as error:
            raise Unsupported(f"syntax error in the rewrite: {error}") from error
        taken = {*here.functions, *here.classes, *here.imports, *here.constants}
        for node in added:
            if not isinstance(node, ast.FunctionDef):
                raise Unsupported(f"line {node.lineno}: a rewrite may only contain functions, no imports or other statements")
            if node.name != target and node.name in taken:
                raise Unsupported(f"{node.name} already exists; pick another name for a helper")
        now = [n for n in added if n.name == target]
        if len(now) != 1:
            raise Unsupported(f"the rewrite must define {target} exactly once")
        before = here.functions[target]
        if ast.dump(before.args) != ast.dump(now[0].args):
            raise Unsupported("keep the function's parameters exactly as they were")
        ring = self.ring(target)
        if ring is not None:
            return self.beside(file, before, rewrite, target, ring, taken)
        lines = rewrite.strip().splitlines()
        doc = ast.get_docstring(before, clean=False)
        if doc is not None and ast.get_docstring(now[0]) is None:
            old_lines = file.splitlines()
            first = before.body[0]
            lines[now[0].body[0].lineno - 1 : now[0].body[0].lineno - 1] = [*old_lines[first.lineno - 1 : first.end_lineno], ""]
        whole = file.splitlines(keepends=True)
        start = min([before.lineno, *(d.lineno for d in before.decorator_list)]) - 1
        return "".join(whole[:start]) + "\n".join(lines) + "\n" + "".join(whole[before.end_lineno :])

    @staticmethod
    def beside(file: str, before: ast.FunctionDef, rewrite: str, target: str, ring: str, taken: set[str]) -> str:
        """A version for whole numbers only: it sits next to the original, which hands over when its domain is the ring of integers."""
        name = f"_{target.lstrip('_')}_ints"
        if name in taken:
            raise Unsupported(f"{name} already exists in this file")
        tree = ast.parse(rewrite)
        spots = [(n.lineno, n.col_offset) for n in ast.walk(tree) if isinstance(n, ast.Name) and n.id == target]
        spots += [(n.lineno, n.col_offset + 4) for n in ast.walk(tree) if isinstance(n, ast.FunctionDef) and n.name == target]
        lines = [line.encode() for line in rewrite.splitlines()]  # ast counts columns in bytes
        for line, column in sorted(spots, reverse=True):
            text = lines[line - 1]
            assert text[column : column + len(target)] == target.encode()
            lines[line - 1] = text[:column] + name.encode() + text[column + len(target) :]
        added = b"\n".join(lines).decode().strip() + "\n\n\n"
        whole = file.splitlines(keepends=True)
        first = next(s for s in before.body if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant)))
        pad = " " * first.col_offset
        args = ", ".join(p.arg for p in before.args.args)
        hand = f"{pad}if {ring}.is_ZZ:\n{pad}    return {name}({args})\n\n"
        start = before.lineno - 1
        return "".join(whole[:start]) + added + "".join(whole[start : first.lineno - 1]) + hand + "".join(whole[first.lineno - 1 :])

    # Inputs

    @cached_property
    def inputs(self) -> Inputs:
        return Inputs(self)

    def cases(self) -> Inputs:
        return self.inputs

    def notes_key(self, target: str) -> tuple[str, str]:
        return str(Path(self.targets[target]["file"]).relative_to(self.package)), target

    def ring(self, target: str) -> str | None:
        return self.notes.ring(*self.notes_key(target))

    def samples(self, target: str) -> list[list[Any]]:
        """At most SAMPLES of the noted inputs, from the smallest to the largest."""
        found = sorted(self.notes.rows[self.notes_key(target)]["samples"], key=lambda s: (len(s), s))
        step = max(1.0, len(found) / SAMPLES)
        real = [[thaw(v) for v in json.loads(found[int(i * step)])] for i in range(min(len(found), SAMPLES))]
        return self.covered(target, real + (self.more[target]() if target in self.more else []))

    def covered(self, target: str, cases: list[list[Any]]) -> list[list[Any]]:
        """The inputs that the theorem speaks of."""
        given, names = self.given.get(target), self.notes.rows[self.notes_key(target)]["names"]
        return [c for c in cases if all(c[names.index(n)] in values for n, values in given.items())] if given else cases


def thaw(value: Any) -> Any:
    if isinstance(value, list):
        return [thaw(v) for v in value]
    if isinstance(value, dict):
        if "b" in value:
            return bytes.fromhex(value["b"])
        if "f" in value:
            return float.fromhex(value["f"])
        if "t" in value:
            return tuple(thaw(v) for v in value["t"])
        if "d" in value:
            return {thaw(k): thaw(v) for k, v in value["d"]}
        return 0
    return value


class Inputs:
    """Real inputs, as the repo's own tests used them."""

    def __init__(self, repo: Repo) -> None:
        self.repo = repo

    def golden(self, target: str) -> list[list[Any]]:
        return self.repo.samples(target)

    def bench(self, target: str) -> list[list[Any]]:
        """The larger half of them, at most 25."""
        if target in self.repo.timed:
            return self.repo.timed[target]()
        found = sorted(self.repo.samples(target), key=lambda c: len(json.dumps(c, default=repr)))
        return found[len(found) // 2 :][-25:]


    def nearby(self, target: str, types: list[Type], count: int, seed: str) -> list[list[Any]]:
        """Real inputs with small changes: a number off by one, an item gone, a zero in front, two arguments made equal."""
        rng = random.Random(f"{seed} {target}")
        real = self.repo.samples(target)
        out = []
        for _ in range(count if real else 0):
            case = [change(rng, v, t, 0.35) for v, t in zip(rng.choice(real), types, strict=True)]
            twins = [(i, j) for i in range(len(types)) for j in range(len(types)) if i != j and types[i] == types[j] and isinstance(types[i], list)]
            if twins and rng.random() < 0.1:
                i, j = rng.choice(twins)
                case[i] = case[j]
            out.append(case)
        return self.repo.covered(target, out)


def change(rng: random.Random, value: Any, t: Type, chance: float) -> Any:
    if t in ("ZZ", "bool") or (isinstance(t, str) and rng.random() > chance):
        return (not value) if t == "bool" and rng.random() < chance / 2 else value
    if t == "int":
        return rng.choice([value + 1, value - 1, -value, 0, 1, -1, value * 2, rng.randint(-9, 9), rng.randint(0, 50)])
    if t == "u8":
        return rng.randrange(256)
    if t == "float":
        return rng.choice([value + 1.0, -value, 0.0, value / 3, float(rng.randint(-9, 9))])
    if t == "str":
        return rng.choice(["", value + " ", value[1:], value.upper(), value + value])
    if t[0] == "opt":
        if value is None or rng.random() < chance / 3:
            return None
        return change(rng, value, t[1], chance)
    if t[0] == "tuple":
        return tuple(change(rng, v, part, chance) for v, part in zip(value, t[1:], strict=True))
    if t[0] in ("list", "seq"):
        items = [change(rng, v, t[1], chance / 3) for v in value]
        if rng.random() < chance:
            how = rng.randrange(6)
            if how == 0 and items:
                items.pop(rng.randrange(len(items)))
            elif how == 1 and items:
                items.insert(rng.randrange(len(items) + 1), rng.choice(items))
            elif how == 2 and t[1] == "int":
                items = [0] * rng.randint(1, 3) + items
            elif how == 3 and t[1] == "int":
                items = items + [0] * rng.randint(1, 3)
            elif how == 4:
                items = items[: rng.randint(0, len(items))]
            elif how == 5 and rng.random() < 0.3:
                items = []
        if t[1] == "u8":
            return bytes(items) if t[0] == "seq" else bytearray(items)
        return tuple(items) if t[0] == "seq" else items
    if t[0] == "dict":
        pairs = {k: change(rng, v, t[2], chance / 3) for k, v in value.items()}
        if pairs and rng.random() < chance / 2:
            pairs.pop(rng.choice(list(pairs)))
        return pairs
    return value


class RepoRunner(Runner):
    """Runs one function of a big package. The new version sits in a fresh copy of its module and calls the rest of the package as it is."""

    def load(self, slot: str, text: str | None) -> None:
        spec = self.project.targets[self.target]
        source = self.project.sources(self.target, text)[0]["text"]
        self.worker.ask(
            {"op": "load", "slot": slot, "root": str(self.project.root), "package": self.project.package, "module": spec["module"], "text": source,
             "target": self.target, "structs": self.structs, "types": self.types, "ret": self.ret, "says": self.module.get("warnings")},
            timeout=120,
        )  # fmt: skip

    def calls(self, slot: str, cases: list[list[Any]], timeout: float = 60, limit: float = 2.0) -> list[dict[str, Any]]:
        return self.worker.ask({"op": "calls", "slot": slot, "cases": cases, "limit": limit}, timeout)

    def bench(self, cases: list[list[Any]], rounds: int, floor_ms: float, timeout: float = 240) -> list[list[int]]:
        """Only inputs on which the original gives a value are timed."""
        fine = [c for c, r in zip(cases, self.calls("old", cases), strict=True) if "ok" in r]
        if not fine:
            raise WorkerError("the original fails on every input that could be timed")
        return super().bench(fine, rounds, floor_ms, timeout)

    def oracle(self, name: str, values: list[Any]) -> Any:
        if not self.oracle_ready:
            self.worker.ask({"op": "oracle", "dir": str(self.project.root), "imports": [], "space": self.project.space, "externs": self.project.externs, "structs": self.structs}, timeout=120)
            self.oracle_ready = True
        specs = {s["name"]: s for s in self.project.externs}
        types, ret = (specs[name]["args"], specs[name]["ret"]) if name in specs else _builtin(name, len(values))
        answer = self.worker.ask({"op": "ask", "name": name, "args": [encode(v, t, self.structs) for v, t in zip(values, types, strict=True)]})
        if "crash" in answer:
            raise WorkerError(answer["crash"])
        return Failed(answer["err"]) if "err" in answer else decode(answer["ok"], ret, self.structs)


__all__ = ["Repo", "RepoProgram", "RepoRunner", "join", "parse", "settle"]
