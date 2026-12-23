"""Puts the kept rewrites together and writes the patch and the morning report."""

from __future__ import annotations

import difflib
import json
import shutil
from pathlib import Path
from typing import Any

from . import checks
from .job import Job, write_json
from .project import Project, Runner
from .sonar import check as sonar_check

KEPT = {"proven", "accepted without proof"}


def jobs(project: Project, run: Path) -> list[Job]:
    return [Job(project, run, t) for t in project.targets if (run / "functions" / t / "state.json").exists()]


def combine(project: Project, run: Path) -> dict[str, Any]:
    """Apply every kept rewrite to a copy of the project, then test all targets on the final code."""
    kept = [j for j in jobs(project, run) if j.state["outcome"] in KEPT]
    out = run / ".work" / "final"
    shutil.rmtree(out, ignore_errors=True)
    shutil.copytree(project.root, out, symlinks=True, ignore=shutil.ignore_patterns("node_modules", "__pycache__"))
    for language in project.config["languages"].values():
        modules = project.root / language["root"] / "node_modules"
        if modules.exists():
            (out / language["root"] / "node_modules").symlink_to(modules)
    final = Project(out)
    for job in kept:
        text = final.splice(job.target, job.accepted())
        (out / final.language(job.target)["root"] / final.targets[job.target]["file"]).write_text(text)
    results = {}
    for target in project.targets:
        text = next(s["text"] for s in final.sources(target) if s["name"] == final.targets[target]["file"])
        with Runner(project, target, run / ".work" / target) as runner:
            cases = [runner.encode(c) for c in project.cases().golden(target)]
            results[target] = checks.tests(runner, text, cases).ok
    patch = []
    for language in project.config["languages"].values():
        for name in language["files"]:
            old, new = (r / language["root"] / name for r in (project.root, out))
            path = f"{language['root']}/{name}"
            patch += difflib.unified_diff(old.read_text().splitlines(True), new.read_text().splitlines(True), f"a/{path}", f"b/{path}")
    (run / "night.patch").write_text("".join(patch))
    result = {"kept": [j.target for j in kept], "tests_on_final_code": results, "all_pass": all(results.values())}
    write_json(run / "final.json", result)
    return result


def report(project: Project, run: Path) -> str:
    """The morning report. Every number in it comes from the run's own files."""
    done = jobs(project, run)
    final = json.loads((run / "final.json").read_text()) if (run / "final.json").exists() else None
    sonar = json.loads((run / "sonar.json").read_text()) if (run / "sonar.json").exists() else None
    sources = sorted({a["by"] for j in done for a in j.state["attempts"]})
    kept = [j for j in done if j.state["outcome"] in KEPT]
    lines = [f"# Morning report: {project.config['name']}", ""]
    if not sonar or not sonar.get("ran") or sonar.get("status") != "OK":
        lines += ["**This night's patch must not be merged yet: the SonarQube gate was not read or is not OK.**", ""]
    if kept:
        lines += [f"{len(kept)} of {len(done)} functions are faster. The changes are in `night.patch`; nothing was merged.", ""]
    else:
        lines += [f"None of the {len(done)} functions changed.", ""]
    lines += [f"Rewrites and proofs came from: {', '.join(sources) or 'nobody yet'}.", ""]
    lines += ["| Function | Result | Speed | Tries (rewrite, proof) | What the check says |", "| --- | --- | --- | --- | --- |"]
    for job in done:
        s = job.state
        speed, why = "", s.get("why", "")
        if s["outcome"] in KEPT:
            t = s["attempts"][s["rewrite"] - 1]["timing"]
            speed = f"{t['speedup']:.2f}x ({t['low']:.2f} to {t['high']:.2f})"
            last = s["attempts"][-1]
            why = f"Lean kernel and nanoda agree; axioms: {', '.join(last['axioms']) or 'none'}" if s["outcome"] == "proven" else "tests and timing only, NOT proven"
        elif s["attempts"]:
            last = s["attempts"][-1]
            if not last["ok"]:
                why = f"{why}{'; ' if why else ''}last refusal: {last['stage']}, {(last['message'].splitlines() or [''])[0][:120]}"
        cells = [f"`{job.target}`", s["outcome"] or f"unfinished ({s['stage']})", speed, f"{job.used('rewrite')}, {job.used('proof')}", why.replace("|", "\\|")]
        lines.append("| " + " | ".join(cells) + " |")
    lines += ["", "## Checks on the final code", ""]
    lines.append("Not run." if final is None else "All regression tests pass with every kept change applied." if final["all_pass"] else f"FAILING: {[t for t, ok in final['tests_on_final_code'].items() if not ok]}")
    lines += ["", "## SonarQube", "", f"SonarQube: {sonar['message'] if sonar else 'not run'}.", ""]
    if sonar and sonar.get("ran"):
        lines += [f"Gate: {sonar['status']}. This gate is for the last analysis of the main branch, not for the patch.", ""]
    if sonar and sonar.get("issues_total") is not None:
        lines += [f"{sonar['issues_total']} open issues; showing up to ten from the last analysis, not the patch.", ""]
        files = {Path(language["root"]) / name
                 for language in project.config["languages"].values() for name in language["files"]}
        ranges = []
        for target in (final or {}).get("kept", [j.target for j in kept]):
            language = project.language(target)
            file = (Path(language["root"]) / project.targets[target]["file"]).as_posix()
            source = (project.root / file).read_text()
            original = project.original(target)
            start = source.find(original)
            if original and start >= 0:
                first = source[:start].count("\n") + 1
                ranges.append((file, first, first + len(original.splitlines()) - 1, target))

        def cell(value: Any) -> str:
            return str(value if value is not None else "").replace("|", "\\|").replace("\r\n", "\n").replace("\r", "\n").replace("\n", "<br>")

        lines += ["| Rule | Severity | File | Line | Message | Changed function |", "| --- | --- | --- | --- | --- | --- |"]
        for issue in sonar.get("issues", [])[:10]:
            issue_parts = Path(issue.get("file") or "").parts
            matches = [file.as_posix() for file in files
                       if file.parts and issue_parts[-len(file.parts):] == file.parts]
            changed = [target for file, first, last, target in ranges
                       if matches == [file] and isinstance(issue.get("line"), int) and first <= issue["line"] <= last]
            cells = [issue.get(key) for key in ("rule", "severity", "file", "line", "message")]
            lines.append("| " + " | ".join(cell(value) for value in [*cells, ", ".join(changed) or "not in a changed function"]) + " |")
        lines += ["", "Function matches use the original source lines from the last analysis; the sample is not a complete issue list.", ""]
    else:
        lines += [(sonar or {}).get("issues_message", "Open issues were not read."), ""]
    lines += [
        "## What a proof here covers", "",
        "- The Lean statement says the new function gives the same result or the same kind of error for every input, and every behaviour of the outside functions.",
        *(["- C++: where the old function has undefined behaviour, such as a signed overflow, the new one may do anything. Where it has none, the new one has none."] if "cpp" in project.config["languages"] else []),
        *(["- Java: whole numbers wrap around as they do in Java, and lists have at most 2147483647 items."] if "java" in project.config["languages"] else []),
        "- It rests on the translation from source to Lean, which is tested against the real code, not proven.",
        "- It does not cover running time, memory, the text of error messages, or inputs that break the type hints.", "",
    ]  # fmt: skip
    text = "\n".join(lines)
    (run / "REPORT.md").write_text(text)
    return text


def sonar(run: Path, root: Path) -> dict[str, Any]:
    result = sonar_check(root)
    write_json(run / "sonar.json", result)
    return result
