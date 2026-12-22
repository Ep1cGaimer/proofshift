"""Tests the translation itself: the real function, the shared form and the Lean code must agree.

A proof about the Lean code is only worth something if the Lean code means what the real code
means. This check runs all three on the same inputs and compares the results bit by bit. It is a
test, not a proof, and the README says so.
"""

from __future__ import annotations

import subprocess
from pathlib import Path
from typing import Any

from .codec import decode
from .gate import lean_env
from .interp import Interpreter
from .lean import error_term, ident, lean_string
from .project import Runner
from .values import Failed, concrete_type, lean_value, ser


def real_text(answer: dict[str, Any], runner: Runner) -> str:
    if "crash" in answer:
        return f"crash {answer['crash']}"
    try:
        value = Failed(answer["err"]) if "err" in answer else decode(answer["ok"], runner.ret, runner.structs)
    except TypeError as error:  # such as sum([]), which is the integer 0 where the type says float
        return f"a value that breaks its type: {error}"
    return ser(value, runner.ret, runner.structs)


def compare(runner: Runner, slot: str, module: dict[str, Any], cases: list[list[Any]]) -> tuple[list[str], list[Interpreter], list[str]]:
    """Real code against the shared form. Gives the mismatches, the recorded calls and the answers."""
    problems, runs, texts = [], [], []
    for number, (case, answer) in enumerate(zip(cases, runner.calls(slot, cases), strict=True)):
        real = real_text(answer, runner)
        run = Interpreter(module, runner.oracle)
        model = ser(run.run(runner.decode_args(case)), runner.ret, runner.structs)
        runs.append(run)
        if model == "E:other:fraction":
            real = model  # a negative power, which the theorem leaves out
        texts.append(real)
        if real != model:
            problems.append(f"case {number}: the real function gave {real[:160]} but the shared form gave {model[:160]}")
    return problems, runs, texts


def lean_check(runner: Runner, module: dict[str, Any], space: str, cases: list[list[Any]], runs: list[Interpreter], texts: list[str], work: Path) -> list[str]:
    """Lean's compiled code against the real answers, with outside calls replayed from the record.
    `Stmt` must already be compiled in `work`."""
    target = module["target"]
    fn = next(f for f in module["fns"] if f["name"] == target)
    used = sorted({name for run in runs for name in run.externs} | _externs_in(work))
    out = ["import NightLemma", "import Stmt", "open NL", "set_option maxRecDepth 100000", ""]
    out += _instances(runner.structs, work)
    for number, (case, run, text) in enumerate(zip(cases, runs, texts, strict=True)):
        tables = [_table(run.tables["fs"], "float", runner), _table(run.tables["is"], "int", runner, True), _table(run.tables["ss"], "str", runner),
                  _table(run.tables["ls"], ["list", "float"], runner), _table(run.tables["fr"], "float", runner, True)]  # fmt: skip
        fields = []
        for name in used:
            spec = module["externs"][name]
            names = [f"a{i}" for i in range(len(spec["args"]))]
            table = _table(run.externs.get(name, {}), spec["ret"], runner, spec["raises"])
            asked = " ++ ".join(f"ser {n}" for n in names) or '""'
            fields.append(f"{ident(name)} := {'fun ' + ' '.join(names) + ' => ' if names else ''}Table.find {table} ({asked})")
        args = " ".join(lean_value(v, t, runner.structs) for v, (_, t) in zip(runner.decode_args(case), fn["params"], strict=True))
        ext = f"(Prog.Ext.mk (F := Float) {' '.join('(' + f.split(':=', 1)[1].strip() + ')' for f in fields)})"
        call = f"letI : Flt Float := execFlt {' '.join(tables)}; Prog.{space}.{ident(target)} (F := Float) {ext} {args}"
        out += [f"def t{number} : IO Unit := do", f"  let got := ser ({call})",
                f"  if got != {lean_string(text)} then IO.println s!\"case {number}: Lean gave {{got}}\"", ""]  # fmt: skip
    out += ["def main : IO Unit := do", *[f"  t{n}" for n in range(len(cases))], '  IO.println "done"']
    (work / "Conform.lean").write_text("\n".join(out) + "\n")
    run_ = subprocess.run(["lean", "--run", "Conform.lean"], cwd=work, env=lean_env(work), capture_output=True, text=True, timeout=600, check=False)  # noqa: S603, S607
    lines = (run_.stdout + run_.stderr).strip().splitlines()
    return [] if lines == ["done"] else lines[:12]


def _table(rows: dict[str, Any], t: Any, runner: Runner, fails: bool = False) -> str:
    def answer(value: Any) -> str:
        if isinstance(value, Failed):
            return f"(.error {error_term(value.kind)})"
        text = lean_value(value, t, runner.structs)
        return f"(.ok {text})" if fails else text

    return "[" + ", ".join(f"({lean_string(k)}, {answer(v)})" for k, v in rows.items()) + "]"


def _externs_in(work: Path) -> set[str]:
    """Outside functions the statement lists, in its own order (sorted by name)."""
    lines = (work / "Stmt.lean").read_text().splitlines()
    at = lines.index("structure Ext (F : Type) where")
    names = set()
    for line in lines[at + 1 :]:
        if not line.startswith("  "):
            break
        names.add(line.split(":", 1)[0].strip().strip("«»"))
    return names


def _instances(structs: dict[str, list[list[Any]]], work: Path) -> list[str]:
    text = (work / "Stmt.lean").read_text()
    out = []
    for line in text.splitlines():
        if line.startswith("structure ") and "Ext" not in line:
            name = line.split()[1]
            plain = name.strip("«»")
            parts = ' ++ "," ++ '.join(f"ser x.{ident(f)}" for f, _ in structs[plain]) or '""'
            empty = ", ".join(f"{ident(f)} := default" for f, _ in structs[plain])
            out += [f"instance : Inhabited (Prog.{name} Float) := ⟨{{ {empty} }}⟩"]
            out += [f"instance : Ser (Prog.{name} Float) := ⟨fun x => \"{{\" ++ {parts} ++ \"}}\"⟩"]
    return [*out, ""]


__all__ = ["compare", "concrete_type", "lean_check", "real_text"]
