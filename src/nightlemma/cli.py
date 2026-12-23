"""The command line. Every command prints one JSON object, so any scheduler can drive it."""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from . import result
from .job import PROOFS, REWRITES, Job, write_json
from .project import Project
from .proposer import make

ROOT = Path(__file__).resolve().parents[2]


def parser() -> argparse.ArgumentParser:
    top = argparse.ArgumentParser(prog="nightlemma", description="Speeds up functions and keeps only rewrites with a checked proof.")
    top.add_argument("--project", type=Path, default=ROOT / "testbed" / "pathfinder")
    commands = top.add_subparsers(dest="command", required=True)

    def add(name: str, help_: str, *names: str) -> argparse.ArgumentParser:
        made = commands.add_parser(name, help=help_)
        for n in names:
            made.add_argument(n, type=Path if n in ("run", "file") else str)
        return made

    add("targets", "list the functions this project offers", "run")
    start = add("start", "make a run folder", "run")
    start.add_argument("--proposer", default="tirion", help="tirion, mailbox:FOLDER or replay:FOLDER[:SECONDS]")
    start.add_argument("--targets", nargs="*", default=[])
    start.add_argument("--no-proof", action="store_true", help="accept on tests and timing alone (for the A/B test)")
    start.add_argument("--allow-trades", action="store_true", help="keep a change that is slower or needs more memory on some inputs, as all runs before the evening of Dec 22, 2026 did")
    start.add_argument("--rewrites", type=int, default=REWRITES)
    start.add_argument("--proofs", type=int, default=PROOFS)
    add("scout", "check that a function can be modelled, and time it", "run", "target")
    add("propose", "ask for one rewrite or proof and keep the answer", "run", "target")
    add("judge", "judge the kept answer", "run", "target")
    add("submit", "judge a rewrite or proof from a file", "run", "target", "kind", "file")
    add("prompt", "print what the next attempt would be asked", "run", "target")
    add("status", "where every function stands", "run")
    add("finish", "combine the kept changes, test them and write the report", "run")
    add("morning", "write the whole-night report and patch", "run")
    return top


def brief(job: Job) -> dict[str, Any]:
    s = job.state
    return {"target": job.target, "stage": s["stage"], "outcome": s["outcome"], "rewrites_left": job.left("rewrite"), "proofs_left": job.left("proof")}


def run(args: argparse.Namespace) -> Any:
    if args.command == "morning":
        from .morning import write

        return write(args.run)
    project = Project(args.project)
    if args.command == "targets":
        return list(project.targets.values())
    if args.command == "start":
        args.run.mkdir(parents=True, exist_ok=True)
        chosen = args.targets or list(project.targets)
        if not (args.run / "run.json").exists():
            write_json(args.run / "run.json", {"proposer": args.proposer, "targets": chosen, "proof_gate": not args.no_proof, "every_front": not args.allow_trades})
        return [brief(Job(project, args.run, t, proof=not args.no_proof, rewrites=args.rewrites, proofs=args.proofs, every_front=not args.allow_trades)) for t in chosen]
    if args.command == "status":
        return [brief(j) for j in result.jobs(project, args.run)]
    if args.command == "finish":
        final = result.combine(project, args.run)
        result.sonar(args.run, ROOT)
        result.report(project, args.run)
        return final
    job = Job(project, args.run, args.target)
    if args.command == "scout":
        job.scout()
        return brief(job)
    if args.command == "prompt":
        return {"prompt": job.prompt()}
    if args.command == "submit":
        entry = job.submit(args.kind, args.file.read_text())
        return {**{k: entry[k] for k in ("ok", "stage", "message")}, **brief(job), "check": entry["stage"]}
    if job.stage == "done":
        return brief(job)
    if args.command == "propose":
        kept = job.propose(make(json.loads((args.run / "run.json").read_text())["proposer"]))
        return {**brief(job), "attempt": kept["number"], "kind": kept["kind"]}
    entry = job.judge()
    return {**brief(job), "ok": entry["ok"], "check": entry["stage"], "message": entry["message"][:300]}


def main(argv: list[str] | None = None) -> int:
    args = parser().parse_args(argv)
    try:
        answer = run(args)
    except (ValueError, KeyError, FileNotFoundError) as error:
        print(json.dumps({"error": f"{type(error).__name__}: {error}"}))
        return 2
    if args.command == "prompt":
        print(answer["prompt"])
    else:
        print(json.dumps(answer, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
