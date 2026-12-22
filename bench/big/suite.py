"""Runs a repo's own tests on one tree, file by file, and compares two trees.

    suite.py run REPO TREE OUT.json [WORKERS] [FILES.txt]
    suite.py compare BEFORE.json AFTER.json
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from setup import HOME, PYTHON

HERE = Path(__file__).resolve().parent
LIMIT = 1500


def one(job: tuple[str, Path, str, Path]) -> tuple[str, int, dict[str, str]]:
    repo, tree, file, folder = job
    out = folder / file.replace("/", "_")
    env = {k: v for k, v in os.environ.items() if k in ("PATH", "HOME", "LANG", "TMPDIR")}
    if repo == "sympy":
        cwd, paths, extra = tree, [str(tree), str(HERE)], []
    else:
        cwd, paths, extra = HOME / "pytorch" / "test", [str(tree), str(HERE), str(HERE / "shims"), str(HOME / "pytorch" / "test")], ["-c", "/dev/null", "--rootdir", "."]
    env |= {"PYTHONPATH": os.pathsep.join(paths), "OUTCOMES": str(out), "PYTHONDONTWRITEBYTECODE": "1", "PYTHONHASHSEED": "0", "OMP_NUM_THREADS": "1"}
    command = [PYTHON, "-m", "pytest", "-q", *extra, "-p", "outcomes", "-p", "no:cacheprovider", file]
    try:
        code = subprocess.run(command, cwd=cwd, env=env, capture_output=True, timeout=LIMIT, check=False).returncode  # noqa: S603
    except subprocess.TimeoutExpired:
        code = -1
    found: dict[str, str] = {}
    for part in out.glob("*.json"):
        found |= json.loads(part.read_text())
    return file, code, found


def run(repo: str, tree: Path, out: Path, workers: int, files: list[str]) -> None:
    with tempfile.TemporaryDirectory(prefix="suite-") as folder, ThreadPoolExecutor(workers) as pool:
        done = list(pool.map(one, [(repo, tree.resolve(), f, Path(folder)) for f in files]))
    codes = {f: c for f, c, _ in done}
    tests = {k: v for _, _, found in done for k, v in found.items()}
    out.write_text(json.dumps({"files": codes, "tests": tests}) + "\n")
    count = {o: sum(v == o for v in tests.values()) for o in sorted(set(tests.values()))}
    print(len(files), "files,", len(tests), "tests,", count, "timed out:", [f for f, c in codes.items() if c == -1])


def compare(before: Path, after: Path) -> dict[str, list[str]]:
    a, b = json.loads(before.read_text())["tests"], json.loads(after.read_text())["tests"]
    return {
        "broken": sorted(t for t, o in a.items() if o == "passed" and b.get(t) not in ("passed", None)),
        "missing": sorted(t for t, o in a.items() if o == "passed" and t not in b),
        "fixed": sorted(t for t, o in a.items() if o == "failed" and b.get(t) == "passed"),
    }


if __name__ == "__main__":
    what, *rest = sys.argv[1:]
    if what == "run":
        which, tree_, out_ = rest[0], Path(rest[1]), Path(rest[2])
        listed = (HOME / ("sympy-tests.txt" if which == "sympy" else "torch-tests.txt")) if len(rest) < 5 else Path(rest[4])
        run(which, tree_, out_, int(rest[3]) if len(rest) > 3 else 4, listed.read_text().split())
    else:
        print(json.dumps(compare(Path(rest[0]), Path(rest[1])), indent=1))
