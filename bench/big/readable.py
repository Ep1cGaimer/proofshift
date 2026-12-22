"""Which functions the widened adapter can read, with types from the repo's own tests: readable.py REPO OUT.json"""

from __future__ import annotations

import ast
import collections
import json
import sys
from pathlib import Path

from setup import OPEN

from nightlemma.ir import Unsupported


def main(which: str, out: Path) -> None:
    repo = OPEN[which]()
    reasons: collections.Counter[str] = collections.Counter()
    where: dict[str, list[str]] = collections.defaultdict(list)
    found = []
    for (file, name), row in sorted(repo.notes.rows.items()):
        module = repo.module_name(repo.root / repo.package / file)
        if repo.module(module) is None:
            reasons["a file the build writes"] += 1
            continue
        repo.add_target(f"{module}:{name}")
        node = repo.module(module).functions.get(name)
        if node is None:
            continue
        try:
            made = repo.translate(name)
            loops = sum(isinstance(n, ast.For | ast.comprehension) for n in ast.walk(node))
            found.append({"module": module, "name": name, "loops": loops, "functions": len(made["fns"]), "calls": row["calls"], "samples": len(row["samples"]), "lines": node.end_lineno - node.lineno + 1})
        except (Unsupported, RecursionError, KeyError, AssertionError) as error:
            text = str(error).split(" [")[0]
            text = text.split(": ", 1)[-1] if text.startswith("line") else text
            reasons[text[:80]] += 1
            where[text[:80]].append(f"{module.split('.')[-1]}.{name}")
    out.write_text(json.dumps({"watched": len(repo.notes.rows), "readable": found, "refused": [[r, c, where[r][:12]] for r, c in reasons.most_common()]}, indent=1) + "\n")
    print(which, "watched", len(repo.notes.rows), "readable", len(found), "with a loop", sum(f["loops"] > 0 for f in found))
    for r, c in reasons.most_common(45):
        print(c, r, "|", *where[r][:5])


if __name__ == "__main__":
    main(sys.argv[1], Path(sys.argv[2]))
