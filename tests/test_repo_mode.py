"""A big-repo target with an outside object, a warning, bytes, and calls that never happen."""

import json
import sys

import pytest

from nightlemma import checks
from nightlemma.conformance import compare
from nightlemma.job import Job
from nightlemma.repo import Repo

FILES = {
    "pack/__init__.py": "",
    "pack/config.py": "class Config:\n    limit = 40\n\n\ndef current():\n    return Config()\n",
    "pack/log.py": "def warn(text, *, source):\n    print(text, source)\n",
    "pack/code.py": """from .config import current
from .log import warn


class TooLarge(Exception):
    pass


def widen(data: bytes, bits: int) -> bytes:
    config = current()
    if len(data) > config.limit:
        raise TooLarge(f"{len(data)} is more than {config.limit}")
    out = bytearray(len(data))
    if not data:
        warn("nothing to do", source=__name__)
    for i in range(len(data)):
        out[i] = data[i] >> bits
    return bytes(out)
""",
}
FAST = """def widen(data: bytes, bits: int) -> bytes:
    config = current()
    if len(data) > config.limit:
        raise TooLarge(f"{len(data)} is more than {config.limit}")
    if not data:
        warn("nothing to do", source=__name__)
    return data.translate(bytes([b >> bits for b in range(256)]))
"""


@pytest.fixture
def repo(tmp_path):
    for name, text in FILES.items():
        (tmp_path / name).parent.mkdir(exist_ok=True)
        (tmp_path / name).write_text(text)
    samples = [[{"b": bytes(range(250, 250 + n % 6)).hex() * (n % 9)}, 1 + n % 3] for n in range(30)]
    row = {"file": "code.py", "name": "widen", "line": 10, "names": ["data", "bits"], "calls": 30, "shapes": {'["bytes", "int"]': 30}, "returns": ["bytes"], "samples": [json.dumps(s) for s in samples]}
    (tmp_path / "types-1.json").write_text(json.dumps([row]))
    made = Repo(tmp_path, "pack", tmp_path, python=sys.executable, externs=[{"name": "current", "pattern": "current()", "args": [], "ret": ["rec", "Config"], "raises": False}],
                space={"current": "pack.config:current"}, warnings={("pack.log", "warn")}, given={"widen": {"bits": [1, 2]}})  # fmt: skip
    made.structs = {"Config": [("limit", "int", None)]}
    made.add_target("pack.code:widen")
    return made


def test_the_statement_covers_the_limit_the_warning_and_the_calls_that_happen(repo, tmp_path):
    module = repo.translate("widen")
    assert repo.samples("widen") and all(bits in (1, 2) for _, bits in repo.samples("widen"))
    with repo.runner("widen", tmp_path) as runner:
        cases = [runner.encode(c) for c in repo.samples("widen")] + [runner.encode([bytes(41), 1]), runner.encode([b"", 1])]
        problems, _, texts = compare(runner, "old", module, cases)
        assert not problems
        assert "nothing to do | source=pack.code" in texts[-1]
        assert texts[-2] == "E:other:TooLarge"
        check = checks.translation(runner, "widen", repo.splice("widen", FAST), cases, tmp_path)
    assert check.ok, check.message
    statement = (tmp_path / "Stmt.lean").read_text()
    assert "(bits = 1 ∨ bits = 2) →" in statement
    assert "It only speaks of calls where bits is one of [1, 2]." in statement
    assert "nothing to do | source=pack.code" in statement


def test_a_change_to_the_warning_is_refused(repo, tmp_path):
    job = Job(repo, tmp_path / "run", "widen", style="rewrite_pr")
    job.scout()
    assert "Only calls where `bits` is one of [1, 2] count" in job.prompt()
    entry = job.submit("rewrite", FAST.replace("nothing to do", "nothing"))
    assert (entry["ok"], entry["stage"]) == (False, "tests")
    assert "nothing to do" in entry["message"]
