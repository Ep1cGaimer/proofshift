"""Checks the proof of the kept change again, in an empty folder: statement from the two sources, Lean's kernel, nanoda.
Then it plants mistakes in the new version, and the same proof must fail for each."""

from __future__ import annotations

import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import mkdtemp

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[1] / "src"), str(HERE)]

from desk import RUN  # noqa: E402
from setup import TARGET, pypdf  # noqa: E402

from nightlemma import checks  # noqa: E402
from nightlemma.gate import write_statement  # noqa: E402
from nightlemma.job import Job  # noqa: E402
from nightlemma.lean import emit  # noqa: E402

MISTAKES = {
    "keeps the unused samples of a row": ("row[:samples_per_row].translate(scaled)", "row.translate(scaled)"),
    "loses the warning": ('Adding padding."', 'Padding."'),
    "swaps the two halves of a byte": ("split[::2] = row.translate(shifted)\n    split[1::2] = row\n", "split[1::2] = row.translate(shifted)\n    split[::2] = row\n"),
    "off by one in the limit": ("if buffer_size > get_configuration()", "if buffer_size >= get_configuration()"),
    "starts one byte late on small pictures": ("data_index = -1", "data_index = 0"),
}

if RUN.name in ("simpler", "final"):
    del MISTAKES["keeps the unused samples of a row"], MISTAKES["swaps the two halves of a byte"]
    MISTAKES["forgets the last byte of a row"] = ("(samples_per_row - index + samples_per_byte - 1) //", "(samples_per_row - index) //")
    MISTAKES["swaps the samples of a byte"] = ("8 - bits * (index + 1)", "bits * index")
if RUN.name == "final":  # it keeps the loop of the original
    MISTAKES["starts one byte late on small pictures"] = ("data_index = 0", "data_index = 1")

repo = pypdf()
one = Job(repo, RUN, TARGET)
good = one.accepted()
proof = (one.folder / one.state["attempts"][-1]["file"]).read_text()
old = repo.translate(TARGET)


def judge(name: str, text: str) -> str:
    folder = Path(mkdtemp(prefix="recheck-"))
    write_statement(folder, emit(old, repo_for[name]))
    verdict = checks.proof(folder, proof, 400)
    return f"{name}: {'PROVEN' if verdict.ok else 'refused at ' + verdict.stage}; axioms {verdict.axioms}; second kernel {verdict.second_kernel}"


texts = {"as kept": good}
for name, (a, b) in MISTAKES.items():
    assert good.count(a) == 1, name
    texts[name] = good.replace(a, b)
repo_for = {n: repo.translate(TARGET, repo.splice(TARGET, t)) for n, t in texts.items()}
with ThreadPoolExecutor(3) as pool:
    for line in pool.map(judge, texts, texts.values()):
        print(line, flush=True)
