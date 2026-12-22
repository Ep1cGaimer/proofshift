"""A change must be better or equal on every front: the gate for speed and memory at all sizes."""

import json
import shutil

import pytest

from nightlemma import fronts
from nightlemma.job import Job
from nightlemma.project import Project

from conftest import ROOT

# Adds up runs of equal numbers. The original looks at the whole list once more for every item.
SOURCE = """
def f(xs: list[int]) -> list[int]:
    out: list[int] = []
    for i in range(len(xs)):
        total = 0
        for x in xs[: i + 1]:
            total += x
        out.append(total)
    return out
"""
SIZES = "[[list(range(n))] for n in (0, 1, 2, 3, 5, 8, 13, 40, 90)]"
BETTER = """
def f(xs: list[int]) -> list[int]:
    out: list[int] = []
    total = 0
    for x in xs:
        total += x
        out.append(total)
    return out
"""
HUNGRY = """
def f(xs: list[int]) -> list[int]:
    copies = [list(xs) for _ in range(12)]
    out: list[int] = []
    total = 0
    for x in copies[0]:
        total += x
        out.append(total)
    return out
"""
SLOW_WHEN_TINY = """
def f(xs: list[int]) -> list[int]:
    steps = 0
    for i in range(60):
        steps += i
    out: list[int] = []
    total = 0
    for x in xs:
        total += x
        out.append(total)
    return out
"""
KEEPS_A_TABLE = """
def _total(x: int, table: list[int] = [n * n for n in range(5000)]) -> int:
    return x


def f(xs: list[int]) -> list[int]:
    out: list[int] = []
    total = 0
    for x in xs:
        total = total + x
        out.append(total)
    return out
"""


def look(project, tmp_path, rewrite):
    return fronts.check(project, "f", tmp_path, project.splice("f", rewrite), rewrite)


@pytest.fixture(scope="module")
def sums(small):
    return small(SOURCE, cases=SIZES, bench=SIZES)


def test_a_change_that_is_better_everywhere_passes(sums, tmp_path):
    found = look(sums, tmp_path, BETTER)
    assert found.ok, found.message()
    assert len(found.points) > 8


def test_faster_but_hungrier_is_refused(sums, tmp_path):
    found = look(sums, tmp_path, HUNGRY)
    assert not found.ok
    assert "MORE MEMORY" in found.message()
    assert any(p.hungrier and not p.slower and p.ratio < 0.5 for p in found.points), "it is much faster on the long list, and that doesn't help it"


def test_faster_but_slower_when_tiny_is_refused(sums, tmp_path):
    found = look(sums, tmp_path, SLOW_WHEN_TINY)
    assert not found.ok
    slow = [p.what for p in found.points if p.slower]
    assert "xs: 1 items" in slow and "xs: 90 items" not in slow
    assert "SLOWER" in found.message() and "xs: 1 items" in found.message()


def test_a_table_that_stays_in_memory_is_refused(sums, tmp_path):
    assert "made once and kept" in look(sums, tmp_path, KEEPS_A_TABLE).message()
    long = BETTER.replace("total = 0", f"total = len({bytes(100)!r}) - 100")
    assert "stays in memory" in look(sums, tmp_path, long).message()


def test_a_little_slower_everywhere_is_refused(sums, tmp_path):
    found = look(sums, tmp_path, SOURCE.replace("total += x", "total += x + 0"))
    assert not found.ok and any(p.slower for p in found.points)


def test_a_copy_of_the_original_is_not_refused(sums, tmp_path):
    found = fronts.check(sums, "f", tmp_path, None, None)
    assert found.ok, found.message()


def test_the_job_refuses_it_before_lean_and_tells_the_model_where(sums, tmp_path):
    job = Job(sums, tmp_path, "f")
    assert job.scout()["stage"] == "rewrite"
    entry = job.submit("rewrite", HUNGRY)
    assert (entry["ok"], entry["stage"]) == (False, "fronts")
    assert "MORE MEMORY" in job.prompt() and "xs: 90 items" in job.prompt()
    assert job.submit("rewrite", BETTER)["stage"] == "translation"
    old_rule = Job(sums, tmp_path / "old", "f", every_front=False)
    old_rule.scout()
    assert old_rule.submit("rewrite", HUNGRY)["ok"], "the old rule let this through"


def test_the_grid_is_the_same_every_time_and_covers_tiny_and_long():
    types = [["list", "int"], ["list", ["list", "int"]], "int"]
    recorded = [[[1] * n, [[1, 2, 3]] * n, n] for n in range(1, 40)]
    points = fronts.grid(recorded, types)
    assert json.dumps(points) == json.dumps(fronts.grid(recorded, types))
    shapes = {(len(a), len(b)) for a, b, _ in points}
    assert {(0, 0), (1, 1), (39, 1), (1, 39), (156, 156)} <= shapes
    assert any(len(b) == 1 and len(b[0]) == 12 for _, b, _ in points), "one long row"


@pytest.mark.parametrize("language", ["typescript", "java", "cpp"])
def test_memory_is_counted_in_the_other_languages(language, tmp_path):
    name, tool = {"typescript": ("nearbyFeatures", "node"), "java": ("runningMaximum", "java"), "cpp": ("prefix_sums", "clang++")}[language]
    if shutil.which(tool) is None:
        pytest.skip(f"{tool} is not here")
    project = Project(ROOT / "testbed" / ("pathfinder" if language == "typescript" else "fleet"))
    name = name if name in project.targets else next(n for n, t in project.targets.items() if t["language"] == language)
    with project.runner(name, tmp_path) as runner:
        runner.load("new", None)
        cases = [[runner.encode(c), None] for c in sorted(project.cases().bench(name), key=lambda c: len(repr(c)))]
        peaks = runner.memory(cases)["peaks"]
    assert len(peaks) == len(cases) and all(new <= old * 1.2 + 200 for old, new in peaks)
    assert max(old for old, _ in peaks) > 100
