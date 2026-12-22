"""One function of pypdf through Night Lemma, with a model at the desk.

    desk.py open FOLDER       the folder that the model works in, with a `crew` command
    desk.py crew COMMAND ...  what that command does
"""

from __future__ import annotations

import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "src"), str(HERE)]

from setup import HOME, PYTHON, TARGET, pypdf  # noqa: E402

from nightlemma.job import Job  # noqa: E402

# The first run, in runs/pypdf itself, was made before a change had to be better on every front.
# "simpler" and "final" are the third and fourth version, made after the last check found the second one slower on PyPy at some sizes.
RUN = HERE.parents[1] / "runs" / "pypdf" / os.environ.get("PYPDF_RUN", "every-front")
REWRITES, PROOFS = 12, 60


def crew(command: str, *args: str) -> None:
    one = Job(pypdf(), RUN, TARGET, rewrites=REWRITES, proofs=PROOFS, style="rewrite_pr")
    if command == "prompt":
        print(one.prompt())
    elif command == "submit":
        kind = "proof" if args[0].endswith(".lean") else "rewrite"
        entry = one.submit(kind, Path(args[0]).read_text(), by=os.environ.get("PYPDF_BY", "Claude subagent"))
        print(("ACCEPTED" if entry["ok"] else "REFUSED") + f" at the {entry['stage']} check\n{entry['message']}")
        if entry["ok"] and kind == "rewrite":
            print(f"{entry['timing']['speedup']:.2f} times as fast. Now prove it: ./crew prompt")
    elif command == "stop":
        one.finish("not proven" if one.stage == "prove" else "no faster rewrite", f"the model stopped: {args[0]}")
    print(f"now: {one.stage}{', ' + one.state['outcome'] if one.state['outcome'] else ''}; {one.left('rewrite')} rewrites and {one.left('proof')} proofs left")


def open_desk(folder: Path) -> None:
    folder.mkdir(parents=True, exist_ok=True)
    one = Job(pypdf(), RUN, TARGET, rewrites=REWRITES, proofs=PROOFS, style="rewrite_pr")
    print(one.scout())
    (folder / "crew").write_text(f'#!/bin/sh\nexec {sys.executable} {HERE / "desk.py"} crew "$@"\n')
    (folder / "crew").chmod(0o755)
    (folder / "task.md").write_text((HERE / "crew.md").read_text().format(target=TARGET, desk=folder.resolve(), rewrites=REWRITES, proofs=PROOFS, tree=HOME / "start", python=PYTHON))


if __name__ == "__main__":
    open_desk(Path(sys.argv[2])) if sys.argv[1] == "open" else crew(*sys.argv[2:])
