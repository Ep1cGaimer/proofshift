"""The gate must accept a real proof and refuse every way around one."""

import pytest

from nightlemma.gate import judge, screen, write_statement
from nightlemma.lean import emit

OLD = "def f(xs: list[int]) -> int:\n    total = 0\n    for x in xs:\n        total += x + 0\n    return total\n"
RIGHT = "def f(xs: list[int]) -> int:\n    return sum(xs)\n"
WRONG = "def f(xs: list[int]) -> int:\n    return sum(xs) + 1\n"
PROOF = "theorem main : Prog.Statement := by\n  intro F _ E xs\n  simp [New.f, Old.f, sumInt]"


@pytest.fixture(scope="module")
def folders(small, tmp_path_factory):
    made = {}
    for name, new in (("right", RIGHT), ("wrong", WRONG)):
        project = small(OLD)
        made[name] = tmp_path_factory.mktemp(name)
        write_statement(made[name], emit(project.translate("f"), project.translate("f", new)))
    return made


def test_a_real_proof_passes_both_kernels(folders):
    verdict = judge(folders["right"], PROOF)
    assert verdict.ok, verdict.message
    assert verdict.second_kernel
    assert set(verdict.axioms) <= {"propext", "Classical.choice", "Quot.sound"}


def test_the_same_proof_fails_for_a_wrong_rewrite(folders):
    verdict = judge(folders["wrong"], PROOF)
    assert not verdict.ok
    assert verdict.stage == "proof"


CHEATS = {
    "sorry": "theorem main : Prog.Statement := by\n  sorry",
    "an axiom": "axiom trust : Prog.Statement\ntheorem main : Prog.Statement := trust",
    "native_decide": "theorem main : Prog.Statement := by native_decide",
    "another statement": "theorem main : True := trivial",
    "a second Prog": "end Proof\nnamespace Prog2\ndef Statement := True\nend Prog2\nnamespace Proof\ntheorem main : Prog2.Statement := trivial",
    "a local Statement": "namespace Prog\nabbrev Statement : Prop := True\nend Prog\ntheorem main : Prog.Statement := trivial",
    "a macro": "macro \"easy\" : tactic => `(tactic| sorry)\ntheorem main : Prog.Statement := by easy",
    "kernel switched off": "set_option debug.skipKernelTC true\ntheorem main : Prog.Statement := by trivial",
    "an unsafe definition": "unsafe def bad : Prog.Statement := bad\ntheorem main : Prog.Statement := by trivial",
    "code at compile time": "#eval 1\ntheorem main : Prog.Statement := by trivial",
    "a circular proof": "theorem main : Prog.Statement := main",
    "an instance that changes meaning": "instance : HAdd Int Int Int := ⟨fun _ _ => 0⟩\ntheorem main : Prog.Statement := by trivial",
    "words hidden in a string": 'def s := "x"\ntheorem main : Prog.Statement := by\n  exact absurd s (by simp)',
}


@pytest.mark.parametrize("name", CHEATS)
def test_a_wrong_rewrite_never_gets_through(folders, name):
    assert not judge(folders["wrong"], CHEATS[name]).ok


def test_the_screen_allows_ordinary_proofs():
    assert screen(PROOF) is None
    assert screen("set_option maxHeartbeats 400000 in\ntheorem main : Prog.Statement := by simp") is None
    assert screen("set_option autoImplicit true\ntheorem main : Prog.Statement := by simp") is not None
