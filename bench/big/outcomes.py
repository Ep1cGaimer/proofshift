"""A pytest plugin that writes the outcome of every test to OUTCOMES (a folder), so that two trees can be compared."""

from __future__ import annotations

import json
import os
from pathlib import Path
from typing import Any

found: dict[str, str] = {}


def pytest_runtest_logreport(report: Any) -> None:
    if report.when == "call" or report.outcome != "passed":
        found[report.nodeid] = "xfailed" if hasattr(report, "wasxfail") and report.skipped else report.outcome


def pytest_unconfigure(config: Any) -> None:
    folder = Path(os.environ["OUTCOMES"])
    folder.mkdir(parents=True, exist_ok=True)
    (folder / f"{os.getpid()}.json").write_text(json.dumps(found))
