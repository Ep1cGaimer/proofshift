"""C++ and Java from end to end on the invented fleet code: rewrite, tests, timing, translation, proof."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest
from conftest import ROOT

from nightlemma import checks
from nightlemma.gate import lean_env
from nightlemma.ir import Unsupported
from nightlemma.job import Job
from nightlemma.project import Project, Runner
from nightlemma.proposer import Replay, code_of

if not (shutil.which("clang++") and shutil.which("javac")) and not os.environ.get("CI"):
    pytest.skip("clang++ and a JDK are needed for C++ and Java", allow_module_level=True)

FLEET = ROOT / "testbed" / "fleet"
ANSWERS = ROOT / "bench" / "fleet" / "answers"


@pytest.fixture(scope="module")
def fleet() -> Project:
    return Project(FLEET)


@pytest.mark.parametrize("target", ["moving_load", "movingLoad"])
def test_a_window_goes_from_rewrite_to_proof(fleet: Project, tmp_path: Path, target: str) -> None:
    job = Job(fleet, tmp_path, target, every_front=False)
    assert job.scout()["stage"] == "rewrite"
    replay = Replay(ANSWERS)
    prompts = []
    while job.stage != "done":
        prompts.append(job.prompt())
        job.propose(replay)
        job.judge()
    assert job.state["outcome"] == "proven", job.state["attempts"][-1]["message"]
    assert job.state["attempts"][-1]["second_kernel"]
    assert job.state["attempts"][0]["timing"]["low"] > 1.1
    rewrite, proof = prompts
    assert ("Signed overflow is the usual trap" in rewrite) == (target == "moving_load")
    assert "foldlM_sliding" in proof
    assert "cAdd_slide" in proof


@pytest.mark.parametrize("target", [t for t in Project(FLEET).targets if t not in ("moving_load", "movingLoad")])
def test_every_other_recorded_proof_still_holds(fleet: Project, tmp_path: Path, target: str) -> None:
    lean = tmp_path / "lean"
    lean.mkdir()
    text = fleet.splice(target, next((ANSWERS / target).glob("01-*")).read_text())
    with Runner(fleet, target, tmp_path) as runner:
        cases = [runner.encode(c) for c in fleet.cases().golden(target)]
        assert checks.tests(runner, text, cases).ok
        check = checks.translation(runner, target, text, cases, lean)
    assert check.ok, check.message
    verdict = checks.proof(lean, (ANSWERS / target / "02-proof.lean").read_text())
    assert verdict.ok, verdict.message


def test_an_overflow_on_the_way_is_refused(fleet: Project, tmp_path: Path) -> None:
    """The tests pass, and on ordinary loads it is right. Lean shows an input where it isn't."""
    lean = tmp_path / "lean"
    lean.mkdir()
    planted = ROOT / "bench" / "fleet" / "planted" / "moving_load-adds-first"
    text = fleet.splice("moving_load", (planted / "moving_load.hpp").read_text())
    with Runner(fleet, "moving_load", tmp_path) as runner:
        cases = [runner.encode(c) for c in fleet.cases().golden("moving_load")]
        assert checks.tests(runner, text, cases).ok
        assert checks.translation(runner, "moving_load", text, cases, lean).ok
        trap = [runner.encode([[2147483647, 0, 1], 2])]
        assert runner.calls("old", trap) == [{"ok": [2147483647, 1]}]
        assert runner.calls("new", trap) == [{"err": "ub"}]
    assert not checks.proof(lean, (ANSWERS / "moving_load" / "02-proof.lean").read_text()).ok
    unit = "instance : Flt Unit := ⟨fun _ => (), fun _ => (), fun _ _ => (), fun _ _ => (), fun _ _ => (), fun _ _ => (), fun _ => (), fun _ => (), fun _ _ => false, fun _ _ => false, fun _ _ => false, fun _ _ => (), fun _ _ => (), fun _ _ => .ok (), fun _ _ => .ok 0, fun _ _ => (), fun _ _ => \"\", fun _ => (), fun xs => xs⟩\nderiving instance DecidableEq for Except\n"
    (lean / "Refute.lean").write_text("import Stmt\nopen NL Prog\nset_option maxRecDepth 100000\n" + unit + (planted / "refute.lean").read_text())
    run = subprocess.run(["lean", "Refute.lean"], cwd=lean, env=lean_env(lean), capture_output=True, text=True, check=False)  # noqa: S603, S607
    assert run.returncode == 0, run.stdout


CPP = "inline std::vector<std::uint32_t> prefix_checksums(const std::vector<std::uint32_t>& words) { return words; }"
JAVA = "static List<String> firstVisits(List<String> stops) { return stops; }"


@pytest.mark.parametrize(
    ("target", "rewrite", "why"),
    [
        ("prefix_checksums", "#define words w\n" + CPP, "# is not allowed"),
        ("prefix_checksums", CPP + "\n}\nnamespace fleet {", "namespace is not allowed"),
        ("prefix_checksums", CPP + "\n} int evil() { return 1;", "braces"),
        ("prefix_checksums", CPP + "\n[[gnu::constructor]] inline void run_early() {}", "is not allowed"),
        ("prefix_checksums", CPP + "\n_Pragma(\"GCC optimize\")", "_Pragma is not allowed"),
        ("prefix_checksums", CPP + "\ninline int cache = 0;", "only contain functions"),
        ("prefix_checksums", CPP + "\nstruct Extra { int a; };", "struct is not allowed"),
        ("prefix_checksums", CPP.replace("& words", "& w").replace("return words", "return w"), "exactly as they were"),
        ("prefix_checksums", CPP + "\ninline std::vector<int> moving_load(int a) { return {a}; }", "moving_load already exists"),
        ("prefix_checksums", CPP.replace("prefix_checksums", "other"), "must define prefix_checksums exactly once"),
        ("prefix_checksums", CPP.replace("return words", 'return words; /* " */ R"(x)"'), "raw strings"),
        ("prefix_checksums", CPP.replace("return words", "return word"), "doesn't compile"),
        ("firstVisits", JAVA + "\n}\nclass Evil {", "plain static methods"),
        ("firstVisits", "static int cache = 0;\n" + JAVA, "plain static methods"),
        ("firstVisits", "@SuppressWarnings(\"all\") " + JAVA, "plain static methods"),
        ("firstVisits", JAVA.replace("stops", "s"), "first line exactly as it was"),
        ("firstVisits", JAVA + "\nstatic int movingLoad(int a) { return a; }", "movingLoad already exists"),
        ("firstVisits", JAVA + JAVA, "exactly once"),
        ("firstVisits", JAVA.replace("return stops;", "return stops"), "doesn't compile"),
    ],
)
def test_a_rewrite_can_only_bring_functions(fleet: Project, target: str, rewrite: str, why: str) -> None:
    with pytest.raises(Unsupported, match=why):
        fleet.splice(target, rewrite)


def test_the_original_is_cut_out_whole(fleet: Project) -> None:
    for target in fleet.targets:
        text = fleet.original(target)
        assert text.endswith("}")
        assert target in text.splitlines()[0]
        assert fleet.splice(target, text) == next(s["text"] for s in fleet.sources(target))


@pytest.mark.parametrize("fence", ["java", "cpp", "c++"])
def test_code_blocks_in_the_new_languages(fence: str) -> None:
    assert code_of(f"Here:\n```{fence}\nint a;\n```", "proof") == ("rewrite", "int a;")
