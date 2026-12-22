"""Runs pypdf's own test files on a copy, side by side, and notes the outcome of every test.

    suite.py TREE OUT.json [--watch FOLDER]
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PYTHON = os.environ.get("PYPDF_PYTHON", "/usr/bin/python3")  # one that already has pytest and pillow


def run(tree: Path, file: str, folder: Path, watch: Path | None) -> dict[str, str]:
    report = folder / (file.replace("/", "_") + ".xml")
    plugins = ["-p", "offline_marks", *(["-p", "watch_types"] if watch else [])]
    env = {**os.environ, "PYTHONPATH": os.pathsep.join([str(tree), str(HERE), str(HERE.parent / "big")]), "PYTHONDONTWRITEBYTECODE": "1", "WATCH_ROOT": str(tree / "pypdf"), "WATCH_OUT": str(watch or folder)}
    subprocess.run([PYTHON, "-m", "pytest", "-o", "addopts=", "-q", "-p", "no:cacheprovider", *plugins, f"--junitxml={report}", file], cwd=tree, env=env, capture_output=True, timeout=500, check=False)
    found = {}
    for case in ET.parse(report).getroot().iter("testcase"):
        kinds = {c.tag for c in case}
        found[f"{file}::{case.get('classname', '').split('.')[-1]}::{case.get('name')}"] = "failed" if kinds & {"failure", "error"} else "skipped" if "skipped" in kinds else "passed"
    return found


def main() -> None:
    tree, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
    watch = Path(sys.argv[4]).resolve() if "--watch" in sys.argv else None
    files = sorted(str(p.relative_to(tree)) for p in (tree / "tests").rglob("test_*.py"))
    tests: dict[str, str] = {}
    with TemporaryDirectory() as folder, ThreadPoolExecutor(3) as pool:
        for found in pool.map(lambda f: run(tree, f, Path(folder), watch), files):
            tests |= found
    counts = {k: sum(v == k for v in tests.values()) for k in ("passed", "skipped", "failed")}
    out.write_text(json.dumps({"counts": counts, "tests": tests}, indent=1) + "\n")
    print(counts, [t for t, v in tests.items() if v == "failed"])


if __name__ == "__main__":
    main()
