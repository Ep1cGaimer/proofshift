import shutil
from pathlib import Path

import pytest

from nightlemma.project import Project

ROOT = Path(__file__).resolve().parents[1]
RECORDINGS = ROOT / "tests" / "recordings"


@pytest.fixture(scope="session")
def project():
    return Project(ROOT / "testbed" / "pathfinder")


@pytest.fixture(scope="session")
def small(tmp_path_factory):
    """Makes a tiny Python project from source text, for tests of one language feature."""
    count = iter(range(10_000))

    def make(source: str, target: str = "f", cases: str = "[]", bench: str = "[]") -> Project:
        root = tmp_path_factory.mktemp(f"small{next(count)}")
        (root / "backend").mkdir()
        (root / "backend" / "code_under_test.py").write_text(source)
        shutil.copy(ROOT / "testbed" / "pathfinder" / "externs.json", root)
        (root / "cases.py").write_text(f"def golden(target):\n    return {cases}\n\n\ndef bench(target):\n    return {bench}\n")
        (root / "nightlemma.json").write_text(
            '{"name": "small", "cases": "cases.py", "languages": {"python": {"root": "backend", "files": ["code_under_test.py"]}},'
            f' "targets": [{{"name": "{target}", "language": "python", "file": "code_under_test.py"}}]}}'
        )
        return Project(root)

    return make
