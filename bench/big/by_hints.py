"""Functions that could be read from their hints alone, to find the test files worth watching: by_hints.py REPO OUT.json"""

from __future__ import annotations

import ast
import collections
import json
import sys
from pathlib import Path

from census import files
from setup import OPEN

from nightlemma.adapters.python import UNKNOWN
from nightlemma.ir import Unsupported
from nightlemma.repo import EMPTY


def main(which: str, out: Path) -> None:
    repo = OPEN[which]()
    repo.types = lambda module, node, program: ([[a.arg, repo.fill(EMPTY, a.annotation, program)] for a in node.args.args], UNKNOWN if node.returns is None else repo.fill(EMPTY, node.returns, program))  # type: ignore[method-assign]
    found = []
    reasons: collections.Counter[str] = collections.Counter()
    where: dict[str, list[str]] = collections.defaultdict(list)
    for path in files(repo.root, repo.package):
        module = repo.module_name(path)
        try:
            here = repo.module(module)
        except (SyntaxError, UnicodeDecodeError):
            continue
        for name, node in here.functions.items():
            repo.add_target(f"{module}:{name}")
            try:
                repo.translate(name)
            except (Unsupported, RecursionError) as error:
                if any(isinstance(n, ast.For | ast.comprehension) for n in ast.walk(node)):
                    text = str(error)
                    why = (text.split(": ", 1)[-1] if text.startswith("line") else text)[:90]
                    reasons[why.split(" [")[0]] += 1
                    where[why.split(" [")[0]].append(name + " " + text[text.find(" ["):][:60])
                continue
            found.append({"module": module, "name": name, "loops": sum(isinstance(n, ast.For | ast.comprehension) for n in ast.walk(node)), "lines": node.end_lineno - node.lineno + 1})
    out.write_text(json.dumps(found, indent=1) + "\n")
    print(which, "readable from hints alone", len(found), "with a loop", sum(f["loops"] > 0 for f in found))
    for f in found:
        if f["loops"]:
            print(f["module"], f["name"], f["loops"], f["lines"])

    for r, c in reasons.most_common(60):
        print(c, r, '|', *where[r][:4], sep='  ')


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]))
