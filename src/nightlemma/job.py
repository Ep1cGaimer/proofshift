"""One function's way through the night: scout, rewrite, prove, record.

Everything is on disk after every step, so a killed run carries on from the last finished one. The
order of steps is Omega's business (crew/night.mjs); this file only knows how to do each step.
"""

from __future__ import annotations

import fcntl
import json
import time
from datetime import UTC, datetime
from pathlib import Path
from typing import Any

from . import checks, fronts
from .conformance import compare
from .ir import Unsupported
from .project import Project, WorkerError
from .proposer import Proposer, ProposerError, code_of

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "lean" / "NightLemma"
SUFFIX = {"python": ".py", "typescript": ".ts", "java": ".java", "cpp": ".hpp"}
LABEL = {"python": "Python", "typescript": "TypeScript", "java": "Java", "cpp": "C++"}
# C++ and Java numbers have a fixed size, so their proofs need the lemmas about that.
MACHINE = ("java", "cpp")

REWRITES = 4
PROOFS = 12


def write_json(path: Path, value: Any) -> None:
    draft = path.with_name(path.name + ".tmp")
    draft.write_text(json.dumps(value, indent=1) + "\n")
    draft.rename(path)


class Job:
    """`proof=False` is the crew without the proof gate; the A/B test uses it. `every_front=False` lets a change be slower or hungrier somewhere, as
    all runs before the evening of Dec 22 did."""

    def __init__(self, project: Project, run: Path, target: str, *, proof: bool = True, rewrites: int = REWRITES, proofs: int = PROOFS, style: str = "rewrite", every_front: bool = True) -> None:
        self.project = project
        self.target = target
        self.language = project.targets[target]["language"]
        run = run.resolve()
        self.folder = run / "functions" / target
        self.work = run / ".work" / target
        self.folder.mkdir(parents=True, exist_ok=True)
        self.work.mkdir(parents=True, exist_ok=True)
        self.file = self.folder / "state.json"
        if self.file.exists():
            self.state = json.loads(self.file.read_text())
        else:
            self.state = {"target": target, "language": self.language, "origin": project.targets[target].get("origin", ""),
                          "stage": "scout", "outcome": None, "proof_gate": proof, "every_front": every_front, "style": style, "limits": {"rewrite": rewrites, "proof": proofs}, "attempts": []}  # fmt: skip
            self.save()

    def save(self) -> None:
        write_json(self.file, self.state)

    @property
    def stage(self) -> str:
        return self.state["stage"]

    def used(self, kind: str) -> int:
        return sum(1 for a in self.state["attempts"] if a["kind"] == kind)

    def left(self, kind: str) -> int:
        return self.state["limits"][kind] - self.used(kind)

    def finish(self, outcome: str, why: str = "") -> None:
        self.state |= {"stage": "done", "outcome": outcome, "why": why}
        self.save()

    # Inputs, in wire form.

    def golden(self, runner: Runner) -> list[list[Any]]:
        return [runner.encode(c) for c in self.project.cases().golden(self.target)]

    def bench(self, runner: Runner) -> list[list[Any]]:
        return [runner.encode(c) for c in self.project.cases().bench(self.target)]

    # Steps.

    def scout(self) -> dict[str, Any]:
        """Can this function be modelled, does the model match the real code, and how slow is it?"""
        if self.stage != "scout":
            return self.state
        hands_off = checks.readers(self.project, self.target)
        if not hands_off.ok:
            self.finish("off limits", hands_off.message)
            return self.state
        try:
            with self.project.runner(self.target, self.work) as runner:
                cases = self.golden(runner)
                problems, _, _ = compare(runner, "old", runner.module, cases)
                if problems:
                    self.finish("not supported", problems[0])
                    return self.state
                runner.load("new", None)
                same = checks.measure(runner, self.bench(runner), rounds=9)
        except (Unsupported, WorkerError) as error:
            self.finish("not supported", str(error))
            return self.state
        self.state |= {"stage": "rewrite", "scout": {"ms": same.old_ms, "tests": len(cases)}}
        self.save()
        return self.state

    def submit(self, kind: str, text: str, by: str = "hand", seconds: float | None = None) -> dict[str, Any]:
        """Judge one rewrite or proof and record the verdict. This is the only way to use up an attempt."""
        if self.stage not in ("rewrite", "prove"):
            raise ValueError(f"{self.target} is at stage {self.stage}; nothing can be submitted")
        if kind == "proof" and self.stage != "prove":
            raise ValueError("no rewrite has passed yet, so there is nothing to prove")
        if self.left(kind) <= 0:
            raise ValueError(f"no {kind} attempts left")
        number = len(self.state["attempts"]) + 1
        name = f"{number:02d}-{kind}{'.lean' if kind == 'proof' else SUFFIX[self.language]}"
        (self.folder / name).write_text(text.rstrip() + "\n")
        start = time.monotonic()
        entry: dict[str, Any] = {"number": number, "kind": kind, "by": by, "answer_seconds": seconds, "file": name, "at": datetime.now(UTC).isoformat(timespec="seconds")}
        entry |= self.judge_proof(text) if kind == "proof" else self.judge_rewrite(text, number)
        entry["check_seconds"] = round(time.monotonic() - start, 2)
        self.state["attempts"].append(entry)
        if entry["ok"]:
            if kind == "proof":
                self.finish("proven")
            elif self.state["proof_gate"]:
                self.state |= {"stage": "prove", "rewrite": number}
            else:
                self.state["rewrite"] = number
                self.finish("accepted without proof")
        elif self.left(kind) <= 0:
            if self.stage == "prove" and kind == "proof":
                self.finish("not proven", "the proof attempts ran out")
            elif self.stage == "rewrite":
                self.finish("no faster rewrite", "the rewrite attempts ran out")
        self.save()
        return entry

    def judge_rewrite(self, text: str, number: int) -> dict[str, Any]:
        steps: list[dict[str, Any]] = []

        def add(check: checks.Check) -> bool:
            steps.append({"stage": check.stage, "ok": check.ok, "message": check.message, "data": check.data})
            return check.ok

        strict = self.state.get("every_front", False)
        hands_off = checks.readers(self.project, self.target)
        check, new_file = checks.form(self.project, self.target, text) if hands_off.ok else (hands_off, None)
        if add(check) and new_file is not None:
            with self.project.runner(self.target, self.work) as runner:
                cases = self.golden(runner)
                passed = add(checks.tests(runner, new_file, cases)) and add(checks.own_tests(self.project, self.target, new_file)) and add(checks.timing(runner, self.bench(runner), *([1 + fronts.TOLERANCE] if strict else [])))
                if passed and strict:
                    passed = add(checks.every_front(self.project, self.target, self.work, new_file, text))
                if passed and self.state["proof_gate"]:
                    add(checks.translation(runner, self.target, new_file, cases, self.lean_folder(number)))
        last = steps[-1]
        timing = next((s["data"] for s in steps if s["stage"] == "timing"), None)
        measured = next((s["data"] for s in steps if s["stage"] == "fronts"), None)
        return {"ok": last["ok"], "stage": last["stage"], "message": last["message"], "timing": timing, **({"fronts": measured} if strict else {})}

    def judge_proof(self, text: str) -> dict[str, Any]:
        self.restore_statement()
        verdict = checks.proof(self.lean_folder(self.state["rewrite"]), text)
        return {"ok": verdict.ok, "stage": verdict.stage, "message": verdict.message, "axioms": verdict.axioms, "second_kernel": verdict.second_kernel}

    def lean_folder(self, number: int) -> Path:
        """Each rewrite has its own folder, so a proof can only ever meet its own statement."""
        folder = self.work / f"lean-{number:02d}"
        folder.mkdir(parents=True, exist_ok=True)
        return folder

    def restore_statement(self) -> None:
        """Lean's build files are not kept with the run, so make them again when they are missing."""
        folder = self.lean_folder(self.state["rewrite"])
        if (folder / "Stmt.olean").exists():
            return
        new_file = self.project.splice(self.target, self.accepted())
        with self.project.runner(self.target, self.work) as runner:
            check = checks.translation(runner, self.target, new_file, self.golden(runner), folder)
        if not check.ok:
            raise RuntimeError(check.message)

    def accepted(self) -> str:
        """The rewrite that is being proven, or was kept."""
        entry = self.state["attempts"][self.state["rewrite"] - 1]
        return (self.folder / entry["file"]).read_text()

    def statement(self) -> str:
        self.restore_statement()
        return (self.lean_folder(self.state["rewrite"]) / "Stmt.lean").read_text()

    # Prompts.

    def prompt(self) -> str:
        return self.prove_prompt() if self.stage == "prove" else self.rewrite_prompt()

    def feedback(self, kind: str, title: str) -> str:
        tried = [a for a in self.state["attempts"] if a["kind"] == kind and not a["ok"] and a["number"] > (self.state.get("rewrite", 0) if kind == "proof" else 0)]
        if not tried:
            return ""
        last = tried[-1]
        text = (self.folder / last["file"]).read_text()
        fence = "lean" if kind == "proof" else self.language
        return f"\n## {title}\n\nYou have {self.left(kind)} left. The last one:\n\n```{fence}\n{text}```\n\nwas refused at the {last['stage']} check:\n\n```\n{last['message']}\n```\n"

    def notes(self, kind: str) -> str:
        """What a model must know about this language, for the ones that need it."""
        file = HERE / "prompts" / f"{kind}_{self.language}.md"
        return file.read_text() if file.exists() else ""

    def covered(self) -> str:
        """The calls that count, when the project says that some never happen."""
        given = getattr(self.project, "given", {}).get(self.target) or {}
        return "".join(f" Only calls where `{name}` is one of {values} count, because no others happen." for name, values in given.items())

    def rewrite_prompt(self) -> str:
        sources = self.project.sources(self.target)
        context = "\n\n".join(f"`{s['name']}`:\n\n```{self.language}\n{s['text'].rstrip()}\n```" for s in sources)
        ms = self.state.get("scout", {}).get("ms")
        return (HERE / "prompts" / f"{self.state['style']}.md").read_text().format(
            language=LABEL[self.language], fence=self.language, target=self.target,
            file=self.project.targets[self.target]["file"], source=self.project.original(self.target), context=context,
            aliases=", except type aliases" if self.language == "typescript" else "", notes=self.notes("rewrite"), profile=f"The original takes {ms} ms on those inputs.\n" if ms else "",
            feedback=self.feedback("rewrite", "Earlier attempts"),
            fronts=(HERE / "prompts" / "fronts.md").read_text() if self.state.get("every_front") else "",
            least="clearly faster" if self.state.get("every_front") else "at least 10% faster",
            covered=self.covered(), subset=(HERE / "prompts" / "subset_python.md").read_text().rstrip() if self.language == "python" else "",
        )  # fmt: skip

    def prove_prompt(self) -> str:
        library = "\n\n".join((LEAN / name).read_text() for name in ("Core.lean", "Lemmas.lean", *(("Bytes.lean",) if any(w in self.statement() for w in ("UInt8", "NL.pyAnd", "NL.pyOr", "NL.pyXor")) else ()), *(("Machine.lean", "MachineLemmas.lean") if self.language in MACHINE else ()), *(("While.lean",) if "whileStep" in self.statement() or "NL.recur" in self.statement() else ())))
        examples = "\n\n".join((HERE / "prompts" / name).read_text().rstrip() for name in ("examples.md", *(("examples_machine.md",) if self.language in MACHINE else ())))
        return (HERE / "prompts" / "prove.md").read_text().format(
            language=LABEL[self.language], fence=self.language, rewrite=self.accepted().rstrip(),
            statement=self.statement().rstrip(), library=library.rstrip(), examples=examples, notes=self.notes("prove"),
            feedback=self.feedback("proof", "Earlier proofs"),
        )  # fmt: skip

    def propose(self, proposer: Proposer) -> dict[str, Any]:
        """Ask for one answer and keep it on disk. After a crash the kept answer is used, not asked for again."""
        file = self.folder / "pending.json"
        number = len(self.state["attempts"]) + 1
        if file.exists():
            kept = json.loads(file.read_text())
            if kept["number"] == number:
                return kept
        wanted = "proof" if self.stage == "prove" else "rewrite"
        start = time.monotonic()
        try:
            kind, text = code_of(proposer.ask(wanted, self.target, number, self.prompt()), wanted)
        except ProposerError as error:
            self.finish("stopped", str(error))
            return {"number": number, "kind": wanted, "error": str(error)}
        if kind == "proof" and wanted == "rewrite":
            self.finish("stopped", "a proof came back where a rewrite was asked for")
            return {"number": number, "kind": kind, "error": self.state["why"]}
        kept = {"number": number, "kind": kind, "text": text, "by": proposer.name, "seconds": round(time.monotonic() - start, 2)}
        write_json(file, kept)
        return kept

    def judge(self) -> dict[str, Any]:
        """Judge once, even when a restarted crew overlaps an orphaned judge."""
        with (self.folder / "judge.lock").open("a") as lock:
            fcntl.flock(lock, fcntl.LOCK_EX)
            self.state = json.loads(self.file.read_text())
            file = self.folder / "pending.json"
            if not file.exists():
                if self.state["attempts"]:
                    return self.state["attempts"][-1]
                raise FileNotFoundError(file)
            kept = json.loads(file.read_text())
            if kept["number"] <= len(self.state["attempts"]):
                # The verdict was saved, but its judge died before cleanup.
                entry = self.state["attempts"][kept["number"] - 1]
            else:
                if self.left(kept["kind"]) <= 0:
                    self.finish("not proven", f"no {kept['kind']} attempts left")
                    return {"ok": False, "stage": "budget", "message": self.state["why"]}
                entry = self.submit(kept["kind"], kept["text"], by=kept["by"], seconds=kept["seconds"])
            file.unlink()
            return entry
