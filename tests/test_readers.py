"""Functions whose code something reads are off limits, also when the tests and Lean would let the change through."""

import textwrap

import pytest
from conftest import RECORDINGS

from nightlemma.job import Job
from nightlemma.project import Project
from nightlemma.readers import Scan, off_limits, python_files

FILES = {
    "pkg/__init__.py": "from .tools import register as also_register\n",
    "pkg/tools.py": """
        import inspect
        import dis as d
        from torch import jit
        import torch.jit._script

        TABLE = {}

        def text_of(function, note=""):
            return note + inspect.getsource(function)

        def register(name, function):
            process(function)
            TABLE[name] = function

        def process(f):
            return torch.jit._script.script(f)

        def register_two(name, low, high):
            for f in (low, high):
                process(f)

        def shown(title):
            def wrap(function):
                print(title, text_of(function))
                return function
            return wrap

        def runs(function):
            return function()

        def loops():
            def run(function):
                d.dis(function)
            return run
    """,
    "pkg/shapes.py": """
        from pkg import also_register
        from .tools import register, register_two, runs, shown, text_of
        import pkg.tools as tools
        import torch

        def copy(xs):
            return [x for x in xs]

        def unary(xs):
            return copy(xs)

        def low(xs):
            return xs

        def high(xs):
            return copy(xs)

        def helper(xs):
            return xs

        def printed(xs):
            return helper(xs)

        def only_run():
            return helper([])

        @shown("a title")
        def decorated(xs):
            return helper(xs)

        @torch.jit.script
        def scripted(xs):
            return xs

        def listed(xs):
            return xs

        def by_keyword(xs):
            return xs

        def dumped(xs):
            return xs

        register("unary", unary)
        also_register("low", low)
        register_two("both", low, high)
        text_of(printed)
        runs(only_run)
        tools.loops()(dumped)
        for f in [listed]:
            tools.process(f)
        register(function=by_keyword, name="k")
        text_of(TABLE["unary"])

        class Model:
            def go(self, xs):
                return torch.compile(self.other(xs))
    """,
}


@pytest.fixture
def package(tmp_path):
    for name, text in FILES.items():
        (tmp_path / name).parent.mkdir(exist_ok=True)
        (tmp_path / name).write_text(textwrap.dedent(text))
    return tmp_path


def test_what_is_marked_and_why(package):
    found = off_limits(python_files(package, "pkg"), package / "cache")
    assert {k.split(":")[1] for k in found["marked"]} == {"unary", "copy", "low", "high", "printed", "decorated", "scripted", "listed", "by_keyword", "dumped"}
    why = found["marked"]["pkg.shapes:copy"]
    assert why.startswith("the code of high is read by register_two > process > torch.jit._script.script at pkg/shapes.py:")
    assert why.endswith("and it calls this function")
    assert "text_of > inspect.getsource" in found["marked"]["pkg.shapes:printed"]
    # Text is read function by function, so what it calls stays free. And what can't be followed is said.
    assert "pkg.shapes:helper" not in found["marked"]
    assert any("text_of" in place for place in found["unknown"])
    assert any("torch.compile" in place for place in found["unknown"])
    assert off_limits(python_files(package, "pkg"), package / "cache") == found


def test_code_without_readers_is_free(package):
    (package / "pkg" / "tools.py").write_text("def register(name, function): return function\nregister_two = runs = shown = text_of = register\n")
    assert set(Scan(python_files(package, "pkg")).marked) == {("pkg.shapes", "scripted")}


def test_a_broken_file_does_not_stop_the_scan(package):
    (package / "pkg" / "broken.py").write_text("def f(:\n")
    assert ("pkg.shapes", "copy") in Scan(python_files(package, "pkg")).marked


def test_a_harmless_looking_change_is_refused(project, tmp_path, monkeypatch):
    """The rewrite below passes everything else. It must stop before the tests, and a function known to be read isn't even tried."""
    text = (RECORDINGS / "latency_summary" / "01-rewrite.py").read_text()
    assert Job(project, tmp_path / "free", "latency_summary", proof=False).scout()["stage"] == "rewrite"
    job = Job(project, tmp_path / "a", "latency_summary")
    job.scout()
    assert job.stage == "rewrite"
    monkeypatch.setattr(Project, "read_by", lambda self, target: "the code of it is read by torch.jit.script at x.py:1")
    entry = job.submit("rewrite", text)
    assert (entry["ok"], entry["stage"]) == (False, "readers")
    assert "read by torch.jit.script" in entry["message"]
    fresh = Job(project, tmp_path / "b", "latency_summary")
    fresh.scout()
    assert fresh.state["outcome"] == "off limits"


def test_the_sample_projects_are_free(project):
    assert all(project.read_by(t) is None for t in project.targets)
