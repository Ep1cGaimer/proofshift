"""Checks that the project installs and that the solver it depends on works."""

from importlib.metadata import version

import z3

import proofshift


def test_installed_version_matches_the_package():
    assert version("proofshift") == proofshift.__version__


def test_solver_proves_a_true_statement_and_rejects_a_false_one():
    x = z3.Int("x")

    solver = z3.Solver()
    solver.add(z3.Not(x + x == 2 * x))
    assert solver.check() == z3.unsat

    solver = z3.Solver()
    solver.add(z3.Not(x + 1 == x))
    assert solver.check() == z3.sat
