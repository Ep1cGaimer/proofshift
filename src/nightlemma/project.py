"""A project under test: its files, its targets and the workers that run its real code."""

from __future__ import annotations

import ast
import contextlib
import importlib.util
import json
import os
import selectors
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any

from .adapters import cpp, java, typed
from .adapters.python import Program
from .codec import decode, encode
from .ir import Unsupported
from .readers import off_limits, python_files
from .values import Failed, plain

HERE = Path(__file__).resolve().parent
TS_ADAPTER = HERE / "adapters" / "typescript.mjs"


# The last three only matter when the tests measure coverage.
KEEP = ("PATH", "HOME", "LANG", "TMPDIR", "NODE_V8_COVERAGE", "COVERAGE_PROCESS_START", "COVERAGE_PROCESS_CONFIG")


class WorkerError(Exception):
    """A worker broke, or ran out of time."""


class Worker:
    """One process that runs real code. It gets a small environment and no secrets."""

    def __init__(self, language: str, cwd: Path, python: str = sys.executable) -> None:
        script = {
            "python": lambda: [python, "-m", "nightlemma.workers.worker"],
            "typescript": lambda: ["node", "--expose-gc", str(HERE / "workers" / "worker.mjs")],
            "java": lambda: ["java", "-cp", str(java.classes()), "Worker"],
            "cpp": lambda: [sys.executable, "-m", "nightlemma.workers.cpp_worker"],
        }[language]()
        env = {k: v for k, v in os.environ.items() if k in KEEP}
        env |= {"PYTHONPATH": str(HERE.parent), "PYTHONHASHSEED": "0", "PYTHONDONTWRITEBYTECODE": "1", "NODE_NO_WARNINGS": "1"}
        self.process = subprocess.Popen(script, cwd=cwd, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)  # noqa: S603
        self.buffer = b""

    def ask(self, request: dict[str, Any], timeout: float = 60) -> Any:
        assert self.process.stdin and self.process.stdout
        try:
            self.process.stdin.write(json.dumps(request).encode() + b"\n")
            self.process.stdin.flush()
        except BrokenPipeError as error:
            raise WorkerError("the worker stopped") from error
        with selectors.DefaultSelector() as selector:
            selector.register(self.process.stdout, selectors.EVENT_READ)
            while b"\n" not in self.buffer:
                if not selector.select(timeout):
                    self.close()
                    raise WorkerError(f"no answer after {timeout:.0f} seconds")
                chunk = os.read(self.process.stdout.fileno(), 1 << 20)
                if not chunk:
                    raise WorkerError("the worker stopped")
                self.buffer += chunk
        line, self.buffer = self.buffer.split(b"\n", 1)
        reply = json.loads(line)
        if "error" in reply:
            raise WorkerError(reply["error"])
        return reply["answer"]

    def close(self) -> None:
        """Let an idle worker end by itself; stop one that is stuck."""
        for pipe in (self.process.stdin, self.process.stdout):
            if pipe:
                with contextlib.suppress(BrokenPipeError):
                    pipe.close()
        try:
            self.process.wait(timeout=2)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()


class Project:
    def __init__(self, root: Path) -> None:
        self.root = root.resolve()
        self.config = json.loads((root / "nightlemma.json").read_text())
        externs = root / "externs.json"
        self.externs = json.loads(externs.read_text()) if externs.exists() else {}
        self.targets = {t["name"]: t for t in self.config["targets"]}
        self._cases: Any = None
        self._off_limits: dict[str, str] | None = None

    def language(self, target: str) -> dict[str, Any]:
        return self.config["languages"][self.targets[target]["language"]]

    def sources(self, target: str, text: str | None = None) -> list[dict[str, str]]:
        """The files this function can see. `text` replaces the file that holds the target."""
        language = self.language(target)
        own = self.targets[target]["file"]
        return [
            {"name": f, "text": text if text is not None and f == own else (self.root / language["root"] / f).read_text()}
            for f in language["files"]
        ]

    def translate(self, target: str, text: str | None = None) -> dict[str, Any]:
        """The shared form of a target, from the repo or from a changed file."""
        language = self.targets[target]["language"]
        sources = self.sources(target, text)
        if language == "python":
            try:
                return Program([s["text"] for s in sources], self.externs["python"]).translate(target)
            except SyntaxError as error:
                raise Unsupported(f"syntax error: {error}") from error
        if language == "java":
            return typed.Program(java.program(sources, target)).translate(target)
        if language == "cpp":
            return typed.Program(cpp.Reader(cpp.Unit(sources)).program(target)).translate(target)
        return self._typescript({"sources": sources, "externs": self.externs["typescript"], "target": target})

    @staticmethod
    def _typescript(request: dict[str, Any]) -> Any:
        run = subprocess.run(["node", str(TS_ADAPTER)], input=json.dumps(request), capture_output=True, text=True, timeout=60, check=False)  # noqa: S603, S607
        if run.returncode != 0:
            raise RuntimeError(run.stderr.strip()[-600:])
        answer = json.loads(run.stdout)
        if "unsupported" in answer:
            raise Unsupported(answer["unsupported"])
        return answer["ok"]

    def original(self, target: str) -> str:
        """The target's source text as it stands in the repo."""
        file = next(s for s in self.sources(target) if s["name"] == self.targets[target]["file"])
        language = self.targets[target]["language"]
        if language == "typescript":
            return self._typescript({"file": file, "target": target})
        if language == "java":
            return java.original(self.sources(target), target)
        if language == "cpp":
            return cpp.original(self.sources(target), target)[1]
        return ast.get_source_segment(file["text"], _python_function(file["text"], target)) or ""

    def splice(self, target: str, rewrite: str) -> str:
        """The target's file with the rewrite in it. Only new functions may come along."""
        sources = self.sources(target)
        file = next(s for s in sources if s["name"] == self.targets[target]["file"])
        language = self.targets[target]["language"]
        if language == "typescript":
            return self._typescript({"sources": sources, "file": file, "target": target, "rewrite": rewrite})
        if language in ("java", "cpp"):
            return {"java": java, "cpp": cpp}[language].splice(sources, target, rewrite)
        try:
            added = ast.parse(rewrite).body
        except SyntaxError as error:
            raise Unsupported(f"syntax error in the rewrite: {error}") from error
        taken = {n.name for s in sources for n in ast.parse(s["text"]).body if isinstance(n, ast.FunctionDef | ast.ClassDef)}
        for node in added:
            if not isinstance(node, ast.FunctionDef):
                raise Unsupported(f"line {node.lineno}: a rewrite may only contain functions, no imports or other statements")
            if node.name != target and node.name in taken:
                raise Unsupported(f"{node.name} already exists; pick another name for a helper")
        now = [n for n in added if n.name == target]  # type: ignore[attr-defined]
        if len(now) != 1:
            raise Unsupported(f"the rewrite must define {target} exactly once")
        before = _python_function(file["text"], target)
        if ast.dump(before.args) != ast.dump(now[0].args) or ast.dump(before.returns) != ast.dump(now[0].returns):  # type: ignore[arg-type, attr-defined]
            raise Unsupported("keep the function's parameters and type hints exactly as they were")
        lines = file["text"].splitlines(keepends=True)
        return "".join(lines[: before.lineno - 1]) + rewrite.strip() + "\n" + "".join(lines[before.end_lineno :])

    def runner(self, target: str, work: Path) -> Runner:
        return Runner(self, target, work)

    def passes_through(self, target: str, text: str | None) -> set[str]:
        """The parameters whose own list or dictionary the result may contain. Only Python in a big repo is looked at so far."""
        return set()

    def read_by(self, target: str) -> str | None:
        """What reads this function's code, instead of only calling it. See readers.py. Only Python is looked at so far."""
        if self.targets[target]["language"] != "python":
            return None
        if self._off_limits is None:
            root = self.root / self.language(target)["root"]
            self._off_limits = off_limits(python_files(root))["marked"]
        module = ".".join(Path(self.targets[target]["file"]).with_suffix("").parts)
        return self._off_limits.get(f"{module}:{target}")

    def own_tests(self, target: str, text: str) -> str | None:
        """What the repo's own tests say about a changed file: None when they pass. Small projects have none besides the recorded inputs."""
        return None

    def cases(self) -> Any:
        """The project's own input generators."""
        if self._cases is None:
            path = self.root / self.config["cases"]
            if str(path.parent) not in sys.path:
                sys.path.append(str(path.parent))
            spec = importlib.util.spec_from_file_location("project_cases", path)
            assert spec and spec.loader
            self._cases = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(self._cases)
        return self._cases


def _python_function(text: str, name: str) -> ast.FunctionDef:
    return next(n for n in ast.parse(text).body if isinstance(n, ast.FunctionDef) and n.name == name)


class Runner:
    """Real code for one target: slot "old" holds the repo's version, slot "new" a rewrite."""

    def __init__(self, project: Project, target: str, work: Path) -> None:
        self.project = project
        self.target = target
        self.work = work.resolve()
        self.module = project.translate(target)
        self.structs = self.module["structs"]
        fn = next(f for f in self.module["fns"] if f["name"] == target)
        self.types = [t for _, t in fn["params"]]
        self.ret = fn["ret"]
        self.worker = Worker(project.targets[target]["language"], project.root, getattr(project, "python", sys.executable))
        self.count = 0
        self.oracle_ready = False
        self.load("old", None)

    def __enter__(self) -> Runner:
        return self

    def __exit__(self, *_: object) -> None:
        self.worker.close()

    def load(self, slot: str, text: str | None) -> None:
        """Copy the source folder, with `text` in place of the target's file, and load it."""
        language = self.project.language(self.target)
        self.count += 1
        folder = self.work / f"{slot}-{os.getpid()}-{self.count}"
        shutil.rmtree(folder, ignore_errors=True)
        for source in self.project.sources(self.target, text):
            path = folder / source["name"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source["text"])
        for name in language.get("link", []):
            (folder / name).symlink_to(self.project.root / language["root"] / name)
        self.worker.ask(
            {
                "op": "load", "slot": slot, "dir": str(folder), "files": language["files"], "target": self.target,
                "structs": self.structs, "types": self.types, "ret": self.ret, "space": self.module.get("space"),
                "undef": self.module.get("undef", []), "undefParams": self.module.get("undefParams", []),
            }
        )  # fmt: skip

    def encode(self, args: list[Any]) -> list[Any]:
        return [encode(plain(a, t, self.structs), t, self.structs) for a, t in zip(args, self.types, strict=True)]

    def decode_args(self, wire: list[Any]) -> list[Any]:
        return [decode(v, t, self.structs) for v, t in zip(wire, self.types, strict=True)]

    def calls(self, slot: str, cases: list[list[Any]], timeout: float = 60) -> list[dict[str, Any]]:
        return self.worker.ask({"op": "calls", "slot": slot, "cases": cases}, timeout)

    def bench(self, cases: list[list[Any]], rounds: int, floor_ms: float, timeout: float = 240) -> list[list[int]]:
        return self.worker.ask({"op": "bench", "cases": cases, "rounds": rounds, "floor_ms": int(floor_ms)}, timeout)

    # For the check on every front; see fronts.py.

    def trial(self, cases: list[list[Any]], seconds: float, domain: str | None = None) -> list[bool]:
        """On which inputs does the original give a value in time?"""
        if self.project.targets[self.target]["language"] == "python":
            return self.worker.ask({"op": "trial", "cases": cases, "seconds": seconds, "domain": domain}, 60 + seconds * len(cases))
        return ["ok" in r for r in self.calls("old", cases)]

    def warm(self, cases: list[list[Any]]) -> None:
        """Let the engine of TypeScript or Java compile both versions first."""
        if self.project.targets[self.target]["language"] in ("typescript", "java"):
            self.worker.ask({"op": "bench", "cases": cases, "rounds": 1, "floor_ms": 1}, 240)

    def at_point(self, case: list[Any], rounds: int, floor_ms: float, domain: str | None = None) -> list[list[float]]:
        """Times of old and new on one input, in nanoseconds with three decimals."""
        found = self.worker.ask({"op": "bench", "cases": [case], "rounds": rounds, "floor_ms": floor_ms, "warm_ms": 60, "fine": 1000, "domain": domain}, 240)
        return [[old / 1000, new / 1000] for old, new in found]

    def memory(self, cases: list[list[Any]]) -> dict[str, Any]:
        """For every [input, domain], what a call needs with the old and the new version."""
        if self.project.targets[self.target]["language"] == "python":
            self.load("again", None)
        return self.worker.ask({"op": "memory", "cases": cases}, 600)

    def oracle(self, name: str, values: list[Any]) -> Any:
        """Ask the real language what an outside function gives."""
        language = self.project.targets[self.target]["language"]
        specs = {s["name"]: s for s in self.project.externs.get(language, [])}
        if not self.oracle_ready and language in ("python", "typescript"):
            root = self.project.root / self.project.language(self.target)["root"]
            self.worker.ask({"op": "oracle", "dir": str(root), "imports": self.project.externs["imports"][language], "externs": self.project.externs[language]})
            self.oracle_ready = True
        types, ret = (specs[name]["args"], specs[name]["ret"]) if name in specs else _builtin(name, len(values))
        answer = self.worker.ask({"op": "ask", "name": name, "args": [encode(v, t, {}) for v, t in zip(values, types, strict=True)]})
        if "crash" in answer:
            raise WorkerError(answer["crash"])
        return Failed(answer["err"]) if "err" in answer else decode(answer["ok"], ret, {})


def _builtin(name: str, count: int) -> tuple[list[Any], Any]:
    floats = ["list", "float"]
    if name.startswith(("java:d2", "cpp:i", "cpp:u")):
        return ["float"], "int"
    if name.startswith(("py:", "js:", "java:", "cpp:")):
        return ["float"], "str"
    if name.startswith(("Math.", "StrictMath.", "std::")):
        return ["float"] * count, "float"
    if name == "round" and count == 2:
        return ["float", "int"], "float"
    return {
        "intDiv": (["int", "int"], "float"),
        "sum": ([floats], "float"),
        "sorted": ([floats], floats),
        "int": (["float"], "int"),
        "round": (["float"], "int"),
    }[name]
