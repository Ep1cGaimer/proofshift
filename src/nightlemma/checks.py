"""The checks one attempt goes through. Each gives a plain verdict that can be shown to a model.

    rewrite:  form -> tests -> timing -> translation
    proof:    Lean's kernel, axioms, a second kernel (see gate.py)
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .conformance import compare, lean_check
from .gate import Verdict, judge, write_statement
from .ir import Unsupported
from .lean import emit
from .project import Project, Runner, WorkerError
from .timing import measure

LEAN_CASES = 6


@dataclass
class Check:
    ok: bool
    stage: str
    message: str = ""
    data: dict[str, Any] = field(default_factory=dict)


def _different(old: dict[str, Any], new: dict[str, Any]) -> str:
    if "crash" in new:
        return new["crash"]
    return f"the original gives {str(old)[:300]} and the rewrite gives {str(new)[:300]}"


def form(project: Project, target: str, rewrite: str) -> tuple[Check, str | None]:
    """Does the rewrite fit in the file? Gives the new file text."""
    try:
        return Check(True, "form"), project.splice(target, rewrite)
    except Unsupported as error:
        return Check(False, "form", str(error)), None


def tests(runner: Runner, text: str, cases: list[list[Any]]) -> Check:
    """Regression tests: the real old and new functions on the project's recorded inputs."""
    try:
        runner.load("new", text)
        pairs = list(zip(runner.calls("old", cases), runner.calls("new", cases), strict=True))
    except WorkerError as error:
        return Check(False, "tests", str(error))
    for number, (old, new) in enumerate(pairs):
        if old != new:
            return Check(False, "tests", f"test {number} fails: {_different(old, new)}")
    return Check(True, "tests", f"{len(pairs)} tests pass")


def timing(runner: Runner, cases: list[list[Any]]) -> Check:
    try:
        result = measure(runner, cases)
    except WorkerError as error:
        return Check(False, "timing", str(error))
    text = f"{result.speedup:.2f} times as fast (95% range {result.low:.2f} to {result.high:.2f})"
    if not result.faster:
        text += "; the low end must reach 1.10"
    return Check(result.faster, "timing", text, result.as_dict())


def translation(runner: Runner, target: str, text: str, cases: list[list[Any]], work: Path) -> Check:
    """Turn both versions into Lean, and test that the Lean code means what the real code means."""
    try:
        module = runner.project.translate(target, text)
        statement = emit(runner.module, module)
    except Unsupported as error:
        return Check(False, "translation", str(error))
    write_statement(work, statement)
    runner.load("new", text)
    for slot, space, chosen in (("old", "Old", runner.module), ("new", "New", module)):
        problems, runs, texts = compare(runner, slot, chosen, cases)
        if not problems:
            some = slice(len(cases) - LEAN_CASES, None)
            problems = lean_check(runner, chosen, space, cases[some], runs[some], texts[some], work)
        if problems:
            return Check(False, "translation", f"the model of the {slot} code doesn't match the real code: {problems[0]}", {"adapter_bug": True})
    return Check(True, "translation", "real code, shared form and Lean agree")


def proof(work: Path, text: str, timeout: float = 180) -> Verdict:
    return judge(work, text, timeout)
