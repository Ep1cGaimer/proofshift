"""Where rewrites and proofs come from. The checks never trust any of these.

- tirion:  Tirion CLI in headless mode, with whatever model the owner has set up in it
- mailbox: a request file, answered by anyone who writes the reply file (a person, or another agent)
- replay:  answers recorded in an earlier run, for demos and tests with no model at all
"""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
from typing import Any, Protocol

BLOCK = re.compile(r"```([\w+-]*)[^\n]*\n(.*?)```", re.DOTALL)


class ProposerError(Exception):
    """No answer came. The attempt doesn't count."""


class Proposer(Protocol):
    name: str

    def ask(self, kind: str, target: str, number: int, prompt: str) -> str: ...


def code_of(answer: str, kind: str) -> tuple[str, str]:
    """The last code block, and whether it is a "proof" or a "rewrite"."""
    blocks = BLOCK.findall(answer)
    if not blocks:
        return kind, answer.strip()
    fence, code = blocks[-1]
    said = {"lean": "proof", "lean4": "proof", "python": "rewrite", "py": "rewrite", "typescript": "rewrite", "ts": "rewrite", "java": "rewrite", "cpp": "rewrite", "c++": "rewrite"}
    return said.get(fence.lower(), kind), code.strip()


class Tirion:
    """Runs `tirion --prompt -` with no tools that write, in an empty folder."""

    name = "tirion"

    def __init__(self, command: str = "tirion", timeout: int = 900, requests: int = 12, extra: list[str] | None = None) -> None:
        self.command = command
        self.timeout = timeout
        self.requests = requests
        self.extra = extra or []

    def arguments(self, folder: str) -> list[str]:
        return [
            self.command, "--prompt", "-", "--cd", folder, "--mode", "ask", "--format", "result-json", "--quiet",
            "--no-subagents", "--ephemeral", "--prompt-permission-mode", "fail-on-ask",
            "--timeout", str(self.timeout), "--max-model-requests", str(self.requests), *self.extra,
        ]  # fmt: skip

    def ask(self, kind: str, target: str, number: int, prompt: str) -> str:
        if shutil.which(self.command) is None:
            raise ProposerError("tirion is not installed; see README.md")
        with tempfile.TemporaryDirectory(prefix="nightlemma-") as folder:
            for wait in (5, 20, 60, None):
                run = subprocess.run(self.arguments(folder), input=prompt, capture_output=True, text=True, timeout=self.timeout + 60, check=False)  # noqa: S603
                if run.returncode != 75 or wait is None:  # 75: the model provider could not be reached
                    break
                time.sleep(wait)
        try:
            result: dict[str, Any] = json.loads(run.stdout)
        except json.JSONDecodeError as error:
            raise ProposerError(f"tirion ended with code {run.returncode}: {run.stderr.strip()[-300:]}") from error
        if result.get("outcome", {}).get("status") != "completed":
            raise ProposerError(f"tirion stopped: {result.get('outcome')}")
        return result["final_text"]


class Mailbox:
    """Writes NAME.request.md and waits for NAME.reply.md."""

    name = "mailbox"

    def __init__(self, folder: Path, timeout: float = 3600, pause: float = 1.0) -> None:
        self.folder = folder
        self.timeout = timeout
        self.pause = pause
        folder.mkdir(parents=True, exist_ok=True)

    def ask(self, kind: str, target: str, number: int, prompt: str) -> str:
        name = f"{target}-{number:02d}-{kind}"
        request, reply = self.folder / f"{name}.request.md", self.folder / f"{name}.reply.md"
        if not reply.exists():
            draft = request.with_suffix(".tmp")
            draft.write_text(prompt)
            draft.rename(request)
        deadline = time.monotonic() + self.timeout
        before = ""
        while True:
            # The file may still be being written, so its text counts once two looks in a row see the same.
            now = reply.read_text() if reply.exists() else ""
            if now and now == before:
                return now
            if time.monotonic() > deadline:
                raise ProposerError(f"no reply to {request.name}")
            before = now
            time.sleep(self.pause)


class Replay:
    """Gives the answers of an earlier run back in order. `delay` makes each one take a while."""

    name = "replay"

    def __init__(self, folder: Path, delay: float = 0) -> None:
        self.folder = folder
        self.delay = delay

    def ask(self, kind: str, target: str, number: int, prompt: str) -> str:
        found = sorted((self.folder / target).glob(f"{number:02d}-*"))
        if not found:
            raise ProposerError(f"nothing recorded for {target}, attempt {number}")
        time.sleep(self.delay)
        fence = {".lean": "lean", ".py": "python", ".ts": "typescript", ".java": "java", ".hpp": "cpp"}[found[0].suffix]
        return f"```{fence}\n{found[0].read_text()}\n```"


def make(spec: str) -> Proposer:
    """`tirion`, `mailbox:FOLDER`, or `replay:FOLDER[:SECONDS]`."""
    kind, _, rest = spec.partition(":")
    if kind == "tirion":
        return Tirion()
    if kind == "mailbox" and rest:
        return Mailbox(Path(rest))
    if kind == "replay" and rest:
        folder, _, delay = rest.partition(":")
        return Replay(Path(folder), float(delay or 0))
    raise ValueError(f"unknown proposer {spec!r}")
