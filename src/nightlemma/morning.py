"""One page for a whole night, assembled from disk rather than model summaries."""

from __future__ import annotations

import difflib
import json
from collections import Counter, defaultdict
from datetime import UTC, datetime
from pathlib import Path
from typing import Any


def cell(value: Any) -> str:
    return str(value).replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace("|", "\\|").replace("\r\n", "\n").replace("\r", "\n").replace("\n", "<br>")


def table(lines: list[str], headings: list[str], rows: list[list[Any]]) -> None:
    lines += ["| " + " | ".join(headings) + " |", "| " + " | ".join("---" for _ in headings) + " |"]
    lines += ["| " + " | ".join(cell(c) for c in row) + " |" for row in rows]
    lines.append("")


def load(path: Path) -> dict[str, Any] | None:
    if not path.exists():
        return None
    try:
        value = json.loads(path.read_text())
    except json.JSONDecodeError:
        return None
    return value if isinstance(value, dict) else None


def instant(value: str) -> datetime:
    parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    if parsed.tzinfo is None:
        raise ValueError("time has no timezone")
    return parsed.astimezone(UTC)


def utc(value: str | None) -> str:
    if not value:
        return "missing"
    try:
        return instant(value).isoformat().replace("+00:00", "Z")
    except ValueError:
        return "missing (invalid time)"


def duration(seconds: float) -> str:
    minutes = int(seconds // 60)
    return f"{minutes // 60} h {minutes % 60} min"


def patch(run: Path, records: list[dict], finished: list[Path]) -> str | None:
    """Compare endpoints, never concatenate overlapping per-pass patches."""
    starts = [e for e in records if e.get("event") == "pass started"]
    original = starts[0].get("project") if starts else None
    if not original or not finished:
        return None
    old, new = Path(original), finished[-1] / ".work" / "final"
    if not old.is_dir() or not new.is_dir():
        return None
    config = load(old / "nightlemma.json")
    if config:
        names = [Path(lang["root"]) / name for lang in config["languages"].values() for name in lang["files"]]
    else:
        names = sorted({p.relative_to(root) for root in (old, new) for p in root.rglob("*") if p.is_file() and not p.is_symlink()})
    chunks = []
    for name in names:
        a, b = old / name, new / name
        if not a.is_file() or not b.is_file():
            return None
        chunks.extend(difflib.unified_diff(a.read_text().splitlines(True), b.read_text().splitlines(True), f"a/{name}", f"b/{name}"))
    return "".join(chunks)


REASONS = {
    "form": "the rewrite was not in the accepted code form",
    "tests": "the rewrite gave different results in tests",
    "repo tests": "the project's tests failed",
    "timing": "the rewrite was not measurably faster",
    "fronts": "the rewrite was slower or used more memory on some inputs",
    "translation": "the rewrite could not be translated and checked exactly",
    "proof": "the proof did not establish the required equality",
    "gate": "the proof did not pass the proof gate",
    "readers": "something reads this function's code",
}


def write(run: Path) -> dict[str, str]:
    records, missing = [], []
    journal = run / "night.jsonl"
    if journal.exists():
        for number, line in enumerate(journal.read_text().splitlines(), 1):
            try:
                records.append(json.loads(line))
            except json.JSONDecodeError:
                missing.append(f"night.jsonl line {number}: missing complete event")
    else:
        missing.append("night.jsonl is missing")
    folders = sorted(p for p in run.glob("pass-*") if p.is_dir())
    finished = []
    by_target = defaultdict(list)
    for folder in folders:
        final = load(folder / "final.json")
        complete = (folder / "REPORT.md").exists() and final is not None
        if complete:
            finished.append(folder)
        else:
            missing.append(f"{folder.name}: unfinished pass; final result is missing")
        config = load(folder / "run.json")
        if config is None:
            missing.append(f"{folder.name}/run.json is missing")
        targets = config.get("targets", []) if config else [p.parent.name for p in (folder / "functions").glob("*/state.json")]
        for target in targets:
            state = load(folder / "functions" / target / "state.json")
            if state is None:
                missing.append(f"{folder.name}: state missing for {target}")
                by_target[target].append((folder.name, {}, False))
            else:
                kept = complete and target in final.get("kept", [])
                by_target[target].append((folder.name, state, kept))
    changed = {t for t, states in by_target.items() if any(kept for _, _, kept in states)}
    proven = {t for t in changed if all(s.get("outcome") == "proven" for _, s, k in by_target[t] if k)}
    elapsed = "missing"
    if records and records[0].get("at") and records[-1].get("at"):
        try:
            elapsed = duration((instant(records[-1]['at']) - instant(records[0]['at'])).total_seconds())
        except ValueError:
            pass
    waits = {"pace": 0.0, "model": 0.0}
    for current, following in zip(records, records[1:]):
        if current.get("event") != "waiting":
            continue
        kind = "pace" if current.get("why") == "pace" else "model"
        try:
            seconds = (instant(following.get("at", "")) - instant(current.get("at", ""))).total_seconds()
            if seconds < 0:
                raise ValueError("events out of order")
            if waits[kind] is not None:
                waits[kind] += seconds
        except ValueError:
            waits[kind] = None
    waiting = {kind: duration(seconds) if seconds is not None else "missing" for kind, seconds in waits.items()}
    answers = sum(len(state.get("attempts", [])) for states in by_target.values() for _, state, _ in states)
    latest = finished[-1] if finished else None
    sonar = load(latest / "sonar.json") if latest else None
    gate = sonar.get("status") if sonar and sonar.get("ran") is True else None
    permission = "OK: may merge as far as the last analysis's gate is concerned; night.patch itself was not scanned" if gate == "OK" else "not mergeable: gate failed" if gate else "unknown: gate not read (missing)"
    lines = ["# The whole night", "", f"{len(proven)} functions are faster than at the start of the night (proven, kept improvements).",
             f"Crew worked: {elapsed} (first to last event in night.jsonl; UTC: {utc(records[0].get('at') if records else None)} to {utc(records[-1].get('at') if records else None)}).",
             f"Waiting: planned pauses {waiting['pace']}; waits for the model {waiting['model']} (recorded waits end at the next event).",
             f"Model answers: {answers} (attempts recorded in state files).",
             f"SonarQube: {permission}.", "", "## Needs you", ""]
    needs = []
    delta = patch(run, records, finished)
    (run / "night.patch").write_text(delta if delta is not None else "")
    if delta is None:
        missing.append("night.patch endpoints missing; patch is empty, not evidence of no changes")
    elif changed:
        needs.append(["Review night.patch", "Read the patch and decide whether to merge; nothing was merged."])
    if gate != "OK":
        needs.append(["SonarQube", "Read the missing gate before deciding to merge." if gate is None else "Resolve the failed quality gate before merging."])
    if changed - proven:
        needs.append(["Unproven changes", ", ".join(sorted(changed - proven)) + ": do not merge without proof."])
    if latest and not load(latest / "final.json").get("all_pass"):
        needs.append(["Final tests", "Final regression tests did not all pass; do not merge."])
    for target, states in by_target.items():
        if target not in changed and any(s.get("outcome") == "stopped" for _, s, _ in states):
            needs.append([target, "never got an answer in a stopped pass; " + "; ".join(s.get("why", "reason missing") for _, s, _ in states if s.get("outcome") == "stopped")])
        if any(s.get("stage") != "done" for _, s, _ in states):
            needs.append([target, "Unfinished work or missing state: decide whether to resume."])
    needs += [["Missing evidence", item] for item in missing]
    table(lines, ["Item", "Action or decision"], needs or [["None", "No action recorded."]])
    lines += ["## Faster now", "", "Speedups below are separate measurements against each pass's input, not a combined speedup.", ""]
    rows = []
    for target in sorted(changed):
        improvements = []
        for name, state, kept in by_target[target]:
            if not kept:
                continue
            rewrite = next((a for a in state.get("attempts", []) if a.get("number") == state.get("rewrite") and a.get("kind") == "rewrite"), {})
            speed = (rewrite.get("timing") or {}).get("speedup")
            measured = f"{speed:g}x" if isinstance(speed, (int, float)) else "speedup missing"
            improvements.append(f"{name}: {measured}; " + ("proven (Lean kernel and nanoda)" if state.get("outcome") == "proven" else "NOT proven"))
        rows.append([target, "; ".join(improvements)])
    table(lines, ["Function", "Pass improvements and proof"], rows)
    lines += ["## Tried and refused", ""]
    rows = []
    for target in sorted(set(by_target) - changed):
        states = by_target[target]
        attempts = [a for _, s, _ in states for a in s.get("attempts", [])]
        counts = Counter(a.get("kind") for a in attempts)
        refusals = Counter(a.get("stage", "missing") for a in attempts if a.get("ok") is False)
        common = refusals.most_common(1)
        reason = REASONS.get(common[0][0], "refusal reason missing or not recognized") if common else "; ".join(s.get("why") or s.get("outcome") or "missing" for _, s, _ in states)
        rows.append([target, counts["rewrite"] if all("attempts" in s for _, s, _ in states) else "missing", counts["proof"] if all("attempts" in s for _, s, _ in states) else "missing", reason])
    table(lines, ["Function", "Rewrites tried", "Proofs tried", "Most common refusal"], rows)
    lines += ["## What went wrong", ""]
    problems = []
    for e in records:
        name = e.get("event", "")
        if (name == "waiting" and e.get("why") != "pace") or name in ("pass failed", "night resumed", "morning failed") or name == "pass started" and e.get("attempt", 1) > 1:
            problems.append([utc(e.get("at")), name, e.get("pass", "—"), e.get("why", "retrying checkpoints" if name == "pass started" else "")])
    if problems:
        table(lines, ["Time (UTC)", "Event", "Pass", "Details"], problems)
    else:
        lines += ["Nothing went wrong in the recorded events.", ""]
    lines += ["## Timeline", ""]
    passes = sorted({e["pass"] for e in records if "pass" in e} | {int(p.name[5:]) for p in folders if p.name[5:].isdigit()})
    rows = []
    for n in passes:
        events = [e for e in records if e.get("pass") == n]
        start = next((e for e in events if e.get("event") == "pass started"), {})
        end = next((e for e in reversed(events) if e.get("event") in ("pass started", "pass finished", "pass failed")), {})
        if end.get("event") == "pass started":
            end = {}  # A retry is still running; the previous failure is not its end.
        kept = end.get("kept")
        rows.append([f"pass-{n:03}", utc(start.get("at")), utc(end.get("at")), ", ".join(kept) if kept else "nothing" if kept == [] else "missing (unfinished or failed)"])
    table(lines, ["Pass", "Start (UTC)", "End (UTC)", "Kept"], rows)
    if sonar:
        table(lines, ["Gate evidence", "Recorded message"], [[latest.name, sonar.get("message", "missing")]])
    (run / "MORNING.md").write_text("\n".join(lines))
    return {"report": str(run / "MORNING.md"), "patch": str(run / "night.patch")}
