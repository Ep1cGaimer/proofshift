"""Java through its own compiler: adapters/java/Tree.java does the reading, this file calls it."""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import tempfile
from functools import cache
from pathlib import Path
from typing import Any

from ..ir import Unsupported

HERE = Path(__file__).resolve().parent / "java"


def clean_env() -> dict[str, str]:
    """Java prints a line for JAVA_TOOL_OPTIONS and the like, and the code under test needs no settings."""
    return {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "LANG", "TMPDIR", "JAVA_HOME")}


@cache
def classes() -> Path:
    """The reader and the worker, compiled once for each version of their source."""
    sources = sorted(HERE.glob("*.java"))
    version = subprocess.run(["java", "-version"], capture_output=True, env=clean_env(), check=True).stderr  # noqa: S603, S607
    digest = hashlib.sha256(version + b"".join(s.read_bytes() for s in sources)).hexdigest()[:16]
    home = Path.home() / ".cache" / "nightlemma"
    done = home / f"java-{digest}"
    if not done.exists():
        home.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=home) as folder:
            subprocess.run(["javac", "-d", f"{folder}/classes", *map(str, sources)], env=clean_env(), check=True)  # noqa: S603, S607
            try:
                Path(folder, "classes").rename(done)
            except OSError:  # another process was first
                if not done.exists():
                    raise
    return done


def ask(request: dict[str, Any]) -> Any:
    if any(c > "\uffff" for s in request["sources"] for c in s["text"]):
        raise Unsupported("characters beyond U+FFFF are not supported, because Java counts them as two")
    run = subprocess.run(["java", "-XX:TieredStopAtLevel=1", "-cp", str(classes()), "Tree"], input=json.dumps(request), capture_output=True, text=True, timeout=120, env=clean_env(), check=False)  # noqa: S603, S607
    if run.returncode != 0:
        raise RuntimeError(run.stderr.strip()[-600:])
    answer = json.loads(run.stdout)
    if "unsupported" in answer:
        raise Unsupported(answer["unsupported"])
    return answer["ok"]


def program(sources: list[dict[str, str]], target: str) -> Any:
    return ask({"op": "tree", "sources": sources, "target": target})


def _method(members: list[dict[str, Any]], target: str) -> dict[str, Any]:
    found = [m for m in members if m["name"] == target]
    if len(found) != 1:
        raise Unsupported(f"{target} must be defined exactly once")
    return found[0]


def original(sources: list[dict[str, str]], target: str) -> str:
    m = _method(ask({"op": "methods", "sources": sources})["members"], target)
    return next(s["text"] for s in sources if s["name"] == m["file"])[m["start"] : m["end"]]


def splice(sources: list[dict[str, str]], target: str, rewrite: str) -> str:
    """The target's file with the rewrite in it. Only new static methods may come along."""
    before = ask({"op": "methods", "sources": sources})["members"]
    # Read on its own first, inside a class: whatever closes that class early shows up as a second one.
    alone = ask({"op": "methods", "sources": [{"name": "Rewrite.java", "text": "class Rewrite {\n" + rewrite + "\n}"}]})
    if alone["types"] != 1 or not all(m["kind"] == "method" and m["plain"] for m in alone["members"]):
        raise Unsupported("a rewrite may only contain plain static methods, without annotations, throws or type parameters")
    old, new = _method(before, target), _method(alone["members"], target)
    if old["head"] != new["head"]:
        raise Unsupported("keep the method's first line exactly as it was")
    taken = {m["name"] for m in before if m["kind"] == "method"} - {target}
    names = [m["name"] for m in alone["members"]]
    for name in names:
        if name in taken or names.count(name) > 1:
            raise Unsupported(f"{name} already exists; pick another name for a helper")
    text = next(s["text"] for s in sources if s["name"] == old["file"])
    return text[: old["start"]] + rewrite.strip() + text[old["end"] :]
