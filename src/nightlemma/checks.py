"""The checks one attempt goes through. Each gives a plain verdict that can be shown to a model.

    rewrite:  readers -> form -> tests -> the repo's tests -> timing -> fronts -> translation
    proof:    Lean's kernel, axioms, a second kernel (see gate.py)
"""

from __future__ import annotations

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from . import fronts
from .conformance import compare, lean_check
from .gate import Verdict, judge, write_statement
from .ir import Unsupported
from .lean import emit
from .project import Project, Runner, WorkerError
from .timing import MIN_SPEEDUP, measure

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


def _answer(result: dict[str, Any]) -> dict[str, Any]:
    """What a call gave, without the note on which lists in it were passed in."""
    return {k: v for k, v in result.items() if k != "shared"}


def readers(project: Project, target: str) -> Check:
    """Is the code itself read by something, and not only called? Then the same values are not enough, whatever the tests and Lean say."""
    why = project.read_by(target)
    return Check(why is None, "readers", f"hands off: {why}. A version that gives the same values can still break that" if why else "")


def own_tests(project: Project, target: str, text: str) -> Check:
    """The repo's own tests for this file, with the change in place."""
    trouble = project.own_tests(target, text)
    return Check(trouble is None, "repo tests", trouble or "")


def sharing(runner: Runner, target: str, text: str, cases: list[list[Any]]) -> str | None:
    """Python hands out lists by reference. If the new version returns the caller's own list where the old one made a copy, a caller
    that changes the result changes its input too. The theorem is about values and can't see that, so this looks at it separately:
    at the source, for lists that might be passed through, and at real runs."""
    before, after = runner.project.passes_through(target, None), runner.project.passes_through(target, text)
    extra = sorted(after - before)
    if extra:
        return f"your version may return the very list or dictionary that came in as `{extra[0]}`, and the original never does. A caller that changes the result would change its own input. Return a copy"
    nearby = getattr(runner.project.cases(), "nearby", None)
    if nearby is not None:
        cases = cases + [runner.encode(c) for c in nearby(target, runner.types, 400, "sharing")]
    for case, old, new in zip(cases, runner.calls("old", cases, 900), runner.calls("new", cases, 900), strict=True):
        more = sorted(set(new.get("shared", [])) - set(old.get("shared", [])))
        if more:
            return f"on {str(runner.decode_args(case))[:300]} your version returns a list that the caller passed in ({more[0]}), and the original returns a copy"
    return None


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
        if _answer(old) != _answer(new):
            return Check(False, "tests", f"test {number} fails: {_different(old, new)}")
    return Check(True, "tests", f"{len(pairs)} tests pass")


def every_front(project: Project, target: str, work: Path, text: str, rewrite: str) -> Check:
    """Not slower and no more memory at any size of the grid. See fronts.py."""
    found = fronts.check(project, target, work, text, rewrite)
    return Check(found.ok, "fronts", found.message(), found.as_dict())


def timing(runner: Runner, cases: list[list[Any]], least: float = MIN_SPEEDUP) -> Check:
    """`least` is 1.10 where only speed on larger inputs counts. With the check on every front, a small gain is enough when it is beyond the noise."""
    try:
        result = measure(runner, cases)
        result.least = least
    except WorkerError as error:
        return Check(False, "timing", str(error))
    text = f"{result.speedup:.2f} times as fast (95% range {result.low:.2f} to {result.high:.2f})"
    if not result.faster:
        text += f"; the low end must reach {least:.2f}"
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
    shared = sharing(runner, target, text, cases)
    if shared:
        return Check(False, "translation", shared)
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
