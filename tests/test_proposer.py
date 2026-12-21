import threading
import time

import pytest

from nightlemma.proposer import Mailbox, ProposerError, Replay, Tirion, code_of, make

FAKE = """#!/usr/bin/env python3
import json, pathlib, sys
here = pathlib.Path(__file__)
count = here.with_suffix(".count")
n = int(count.read_text()) + 1 if count.exists() else 1
count.write_text(str(n))
prompt = sys.stdin.read()
here.with_suffix(".args").write_text(" ".join(sys.argv[1:]))
MODE = "{mode}"
if MODE == "flaky" and n == 1:
    sys.exit(75)
if MODE == "stopped":
    print(json.dumps({{"final_text": "", "outcome": {{"status": "incomplete", "reason": "step_limit"}}}}))
    sys.exit(1)
if MODE == "broken":
    print("no json")
    sys.exit(2)
print(json.dumps({{"final_text": "Here it is.\\n```python\\nprint(" + str(len(prompt)) + ")\\n```", "outcome": {{"status": "completed"}}}}))
"""


def fake(tmp_path, mode):
    file = tmp_path / "tirion"
    file.write_text(FAKE.format(mode=mode))
    file.chmod(0o755)
    return file


def test_the_last_code_block_counts():
    assert code_of("a\n```python\nx\n```\nb\n```python\ny\n```", "rewrite") == ("rewrite", "y")
    assert code_of("```python\nx\n```", "proof") == ("rewrite", "x")
    assert code_of("```lean\nx\n```", "proof") == ("proof", "x")
    assert code_of("just text ", "proof") == ("proof", "just text")


def test_tirion_is_called_headless_and_read_only(tmp_path):
    """A stand-in script plays Tirion here: this tests the call, not Tirion."""
    file = fake(tmp_path, "good")
    answer = Tirion(str(file)).ask("rewrite", "f", 1, "hello")
    assert code_of(answer, "rewrite") == ("rewrite", "print(5)")
    args = file.with_suffix(".args").read_text()
    assert "--mode ask" in args
    assert "--format result-json" in args
    assert "--max-model-requests" in args


def test_tirion_retries_a_lost_connection(tmp_path, monkeypatch):
    monkeypatch.setattr(time, "sleep", lambda _: None)
    file = fake(tmp_path, "flaky")
    assert "print" in Tirion(str(file)).ask("rewrite", "f", 1, "hello")
    assert file.with_suffix(".count").read_text() == "2"


@pytest.mark.parametrize("mode", ["stopped", "broken"])
def test_tirion_failures_are_not_answers(tmp_path, mode):
    with pytest.raises(ProposerError):
        Tirion(str(fake(tmp_path, mode))).ask("rewrite", "f", 1, "hello")


def test_tirion_missing():
    with pytest.raises(ProposerError, match="not installed"):
        Tirion("no-such-tirion").ask("rewrite", "f", 1, "hello")


def test_mailbox(tmp_path):
    box = Mailbox(tmp_path, timeout=5, pause=0.01)

    def answer():
        while not (tmp_path / "f-01-rewrite.request.md").exists():
            time.sleep(0.01)
        (tmp_path / "f-01-rewrite.reply.md").write_text("hi")

    threading.Thread(target=answer).start()
    assert box.ask("rewrite", "f", 1, "please") == "hi"
    with pytest.raises(ProposerError):
        Mailbox(tmp_path, timeout=0.05, pause=0.01).ask("rewrite", "g", 1, "please")


def test_replay_and_names(tmp_path):
    (tmp_path / "f").mkdir()
    (tmp_path / "f" / "01-rewrite.py").write_text("x")
    assert code_of(Replay(tmp_path).ask("rewrite", "f", 1, ""), "rewrite") == ("rewrite", "x")
    with pytest.raises(ProposerError):
        Replay(tmp_path).ask("rewrite", "f", 2, "")
    assert make("tirion").name == "tirion"
    assert make(f"mailbox:{tmp_path}").name == "mailbox"
    assert make(f"replay:{tmp_path}:2").delay == 2
    with pytest.raises(ValueError, match="unknown"):
        make("oracle")
