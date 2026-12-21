"""The gate. Lean's kernel decides; everything here only sets up the question.

Order of trust:
1. Stmt.lean is written by plain code and compiled before the model's proof is seen.
2. Proof.lean is the model's text. Commands that could run code or change Lean itself are refused.
3. Check.lean states the fixed theorem again and uses the proof. Its axioms are listed and checked.
4. The finished theorem is exported and checked again by nanoda, a second kernel written in Rust.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import time
from dataclasses import asdict, dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LIBRARY = ROOT / "lean" / ".lake" / "build" / "lib" / "lean"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BANNED_WORDS = (
    "sorry admit axiom native_decide ofReduceBool ofReduceNat trustCompiler unsafe implemented_by extern csimp macro macro_rules "
    "syntax notation infix infixl infixr prefix postfix elab elab_rules declare_syntax_cat run_cmd run_elab run_meta run_tac by_elab "
    "initialize builtin_initialize import include_str dbg_trace opaque IO unsafeCast lcProof reduceBool debug skipKernelTC "
    "evalDecl addDecl Elab Meta ptrEq unsafeIO instance"
).split()
BANNED_RE = re.compile(r"(?<![\w.'])(" + "|".join(BANNED_WORDS) + r")(?![\w'])|(?<![\w'])Lean\.|open\s+Lean|#\w+|«")
OPTION_RE = re.compile(r"set_option\s+([\w.]+)")
ALLOWED_OPTIONS = {"maxHeartbeats", "maxRecDepth", "linter.unusedVariables", "linter.unusedSimpArgs"}


@dataclass
class Verdict:
    ok: bool
    stage: str
    message: str = ""
    axioms: list[str] = field(default_factory=list)
    second_kernel: bool = False
    seconds: float = 0.0

    def as_dict(self) -> dict[str, object]:
        return asdict(self)


def screen(proof: str) -> str | None:
    """A reason to refuse the proof text, or None."""
    text = re.sub(r'"(?:[^"\\]|\\.)*"', '""', proof)
    found = BANNED_RE.search(text)
    if found:
        return f"`{found.group(0).strip()}` is not allowed in a proof"
    for option in OPTION_RE.findall(text):
        if option not in ALLOWED_OPTIONS:
            return f"set_option {option} is not allowed in a proof"
    if not re.search(r"\btheorem\s+main\s*:\s*Prog\.Statement\b", text):
        return "the proof must contain `theorem main : Prog.Statement`"
    return None


def lean_env(work: Path) -> dict[str, str]:
    """A small environment with no secrets. A Lean that scripts/setup.sh installed comes first."""
    keep = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "LANG", "TMPDIR")}
    keep["PATH"] = os.pathsep.join([*map(str, ROOT.glob(".tools/lean-*/bin")), keep.get("PATH", "")])
    return {**keep, "LEAN_PATH": f"{LIBRARY}:{work}"}


def compile_module(work: Path, module: str, timeout: float) -> tuple[bool, str]:
    command = ["lean", "-M", "6000", "-o", f"{module}.olean", f"{module}.lean"]
    try:
        run = subprocess.run(command, cwd=work, env=lean_env(work), capture_output=True, text=True, timeout=timeout, check=False)
    except subprocess.TimeoutExpired:
        return False, f"Lean ran out of time after {timeout:.0f} seconds on {module}.lean"
    return run.returncode == 0, (run.stdout + run.stderr).strip()


def useful(output: str, limit: int = 12000) -> str:
    """Lean's errors and traces without its style warnings and hints."""
    blocks = re.split(r"(?m)^(?=\w+\.lean:\d+:\d+: )", output)
    kept = [b.rstrip() for b in blocks if b.strip() and not re.match(r"\w+\.lean:\d+:\d+: warning", b)]
    kept = [re.sub(r"(?ms)^(Hint|Note):.*", "", b).rstrip() for b in kept]
    text = "\n".join(kept)
    return text if len(text) <= limit else text[:limit] + "\n... (cut)"


def write_statement(work: Path, statement: str, timeout: float = 120) -> None:
    """Compile the fixed statement. A failure here is a bug in this project, not in the rewrite."""
    work.mkdir(parents=True, exist_ok=True)
    (work / "Stmt.lean").write_text(statement)
    ok, output = compile_module(work, "Stmt", timeout)
    if not ok:
        raise RuntimeError(f"the generated statement does not compile:\n{output}")


def second_kernel(work: Path, timeout: float = 120) -> tuple[bool, str]:
    export = work / "proof.export"
    with export.open("w") as out:
        run = subprocess.run(["leanexport", "Check", "--", "Check.main"], cwd=work, env=lean_env(work), stdout=out, stderr=subprocess.PIPE, text=True, timeout=timeout, check=False)
    if run.returncode != 0:
        return False, run.stderr.strip()
    config = {
        "export_file_path": str(export),
        "use_stdin": False,
        "permitted_axioms": sorted(ALLOWED_AXIOMS),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "pp_declars": ["Check.main"],
        "pp_to_stdout": True,
    }
    (work / "nanoda.json").write_text(json.dumps(config))
    check = subprocess.run(["nanoda_bin", "nanoda.json"], cwd=work, env=lean_env(work), capture_output=True, text=True, timeout=timeout, check=False)
    export.unlink(missing_ok=True)
    return check.returncode == 0, (check.stderr or check.stdout).strip()[-800:]


def judge(work: Path, proof: str, timeout: float = 180) -> Verdict:
    """Check one proof against the statement already compiled in `work`."""
    start = time.monotonic()

    def done(ok: bool, stage: str, message: str = "", **extra: object) -> Verdict:
        return Verdict(ok, stage, message, seconds=round(time.monotonic() - start, 3), **extra)  # type: ignore[arg-type]

    reason = screen(proof)
    if reason:
        return done(False, "screen", reason)
    for name in ("Proof", "Check"):
        (work / f"{name}.olean").unlink(missing_ok=True)
    (work / "Proof.lean").write_text(f"import Stmt\nopen NL Prog\nnamespace Proof\n\n{proof}\n\nend Proof\n")
    ok, output = compile_module(work, "Proof", timeout)
    if not ok:
        return done(False, "proof", useful(output))
    (work / "Check.lean").write_text(
        "import Proof\n\ntheorem Check.main : Prog.Statement := Proof.main\n\n#print axioms Check.main\n"
    )
    ok, output = compile_module(work, "Check", timeout)
    if not ok:
        return done(False, "statement", output)
    listed = re.search(r"depends on axioms: \[(.*?)\]", output, re.DOTALL)
    axioms = [a.strip() for a in listed.group(1).split(",")] if listed else []
    if not listed and "does not depend on any axioms" not in output:
        return done(False, "axioms", output)
    extra = set(axioms) - ALLOWED_AXIOMS
    if extra:
        return done(False, "axioms", f"the proof uses {', '.join(sorted(extra))}", axioms=axioms)
    ok, message = second_kernel(work)
    if not ok:
        return done(False, "second kernel", message, axioms=axioms)
    return done(True, "proven", axioms=axioms, second_kernel=True)


def clear(work: Path) -> None:
    shutil.rmtree(work, ignore_errors=True)
