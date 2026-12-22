"""Puts the proven change into the second copy of pypdf and writes the patch."""

from __future__ import annotations

import difflib
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "src"), str(HERE)]

from desk import RUN  # noqa: E402
from setup import HOME, TARGET, pypdf  # noqa: E402

from nightlemma.job import Job  # noqa: E402

repo = pypdf()
one = Job(repo, RUN, TARGET)
assert one.state["outcome"] == "proven", one.state["outcome"]
file = repo.targets[TARGET]["file"]
old, new = (HOME / "start" / file).read_text(), repo.splice(TARGET, one.accepted())
(HOME / "new" / file).write_text(new)
patch = "".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True), f"a/{file}", f"b/{file}"))
(RUN / "bits2byte.patch").write_text(patch)
print(patch)
