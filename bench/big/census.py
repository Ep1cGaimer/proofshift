"""How much of a repo the Python adapter can read, function by function, with no help and no changes.

    census.py REPO PACKAGE OUT.json
"""

from __future__ import annotations

import ast
import collections
import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "src"))

from nightlemma.adapters.python import Program  # noqa: E402
from nightlemma.ir import Unsupported  # noqa: E402

SKIP = {"tests", "test", "testing", "_vendor", "vendored_templates", "benchmarks"}


def files(repo: Path, package: str) -> list[Path]:
    return [p for p in sorted((repo / package).rglob("*.py")) if not SKIP & set(p.relative_to(repo).parts)]


def main(repo: Path, package: str, out: Path) -> None:
    reasons: collections.Counter[str] = collections.Counter()
    readable, total, nested = [], 0, 0
    for path in files(repo, package):
        try:
            text = path.read_text()
            tree = ast.parse(text)
        except (SyntaxError, UnicodeDecodeError):
            continue
        top = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
        nested += sum(isinstance(n, ast.FunctionDef | ast.AsyncFunctionDef) for n in ast.walk(tree)) - len(top)
        for node in top:
            total += 1
            try:
                Program([text], []).translate(node.name)
                loops = sum(isinstance(n, ast.For | ast.comprehension) for n in ast.walk(node))
                readable.append({"file": str(path.relative_to(repo)), "name": node.name, "loops": loops})
            except Unsupported as error:
                reasons[str(error).split(": ", 1)[-1].split(" [")[0][:70]] += 1
            except RecursionError:
                reasons["too deep"] += 1
    out.write_text(json.dumps({"module_level": total, "methods_and_nested": nested, "readable": readable, "refused": reasons.most_common(40)}, indent=1) + "\n")
    print(package, "module-level", total, "methods and nested", nested, "readable", len(readable), "with a loop", sum(r["loops"] > 0 for r in readable))
    print(*reasons.most_common(12), sep="\n")


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2], Path(sys.argv[3]))
