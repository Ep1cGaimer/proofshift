"""Random C++ and Java programs: does the shared form mean what the compiled program does?

Every program mixes number types, casts, shifts, division, branches, loops and list updates at
random. It runs for real and in the shared form on random inputs, extreme numbers included, and the
two must agree on every result, exception and case of undefined behaviour.

    python bench/fleet/fuzz.py [PROGRAMS] [OUT.jsonl]
"""

from __future__ import annotations

import json
import random
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT / "src"), str(ROOT / "tests")]

from samples import FILES, project, value  # noqa: E402

from nightlemma.conformance import compare  # noqa: E402
from nightlemma.ir import Unsupported  # noqa: E402
from nightlemma.project import Runner  # noqa: E402

INPUTS = 300
TYPES = {"java": ["int", "long", "double"], "cpp": ["int", "long", "unsigned", "double"]}


class Program:
    def __init__(self, language: str, seed: int) -> None:
        self.rng = random.Random(f"{language} {seed}")
        self.java = language == "java"
        self.types = TYPES[language]
        self.vars = [("a", "int"), ("b", "int"), ("c", "long"), ("x", "double"), *([] if self.java else [("u", "unsigned")])]
        self.fixed = {"a", "b", "c", "x", "u"}
        self.count = 0

    def pick(self, *options: Any) -> Any:
        return self.rng.choice(options)

    def leaf(self, t: str) -> str:
        known = [n for n, k in self.vars if k == t]
        if known and self.rng.random() < 0.75:
            return self.rng.choice(known)
        number = self.rng.choice([0, 1, 2, 3, 5, 7, 31, 100]) if self.rng.random() < 0.9 else self.pick(65535, 2147483647)
        return {"int": str(number), "long": f"{number}L", "unsigned": f"{number}u", "double": self.pick("0.5", "2.0", "-1.25", "1e10", "0.1")}[t]

    def number(self, depth: int) -> str:
        """A number of any type, so that the languages have to convert."""
        return self.expr(self.rng.choice(self.types), depth)

    def cast(self, t: str, e: str) -> str:
        return f"({t}) ({e})" if self.java else f"static_cast<{t}>({e})"

    def expr(self, t: str, depth: int) -> str:
        """An expression whose value has type `t` once it is assigned."""
        if depth <= 0:
            return self.leaf(t)
        a, b = self.expr(t, depth - 1), self.expr(t, depth - 1)
        kind = self.rng.random()
        if t == "double":
            if kind < 0.55:
                return f"({a} {self.pick('+', '-', '*', '/')} {b})"
            if kind < 0.75:
                return f"({self.expr(self.pick('int', 'long'), depth - 1)} {self.pick('+', '*')} {a})"
            name = "Math" if self.java else "std"
            return self.pick(f"{name}{'.' if self.java else '::'}abs({a})", f"{name}{'.' if self.java else '::'}{self.pick('max', 'min')}({a}, {b})", f"({self.test(depth - 1)} ? {a} : {b})")
        if kind < 0.35:
            return f"({a} {self.pick('+', '-', '*')} {b})"
        if kind < 0.45:
            return f"({a} {self.pick('&', '|', '^')} {b})"
        if kind < 0.55:
            return f"({a} {self.pick('/', '%')} {b})" if self.rng.random() < 0.2 else f"({a} {self.pick('/', '%')} ({b} | 1))"
        if kind < 0.65:
            return f"({a} {self.pick('<<', '>>', *(['>>>'] if self.java else []))} {self.pick(1, 3, 17, 5, 2, 'a')})"
        if kind < 0.72:
            return f"(-{a})" if t != "unsigned" else f"(~{a})"
        if kind < 0.8:
            return f"({self.test(depth - 1)} ? {a} : {b})"
        if kind < 0.9:
            return self.cast(t, self.number(depth - 1))
        if t == "long" or (t == "unsigned" and not self.java):
            return f"({self.expr('int', depth - 1)} {self.pick('+', '-', '*')} {a})"
        return f"{'Math.' if self.java else 'std::'}{self.pick('max', 'min')}({a}, {b})"

    def test(self, depth: int) -> str:
        a, b = self.number(depth), self.number(depth)
        test = f"({a} {self.pick('<', '<=', '>', '>=', '==', '!=')} {b})"
        return f"({test} {self.pick('&&', '||')} !({self.leaf('int')} > {self.leaf('long')}))" if self.rng.random() < 0.3 else test

    def block(self, depth: int, pad: str) -> list[str]:
        saved = list(self.vars)
        out = [line for _ in range(self.rng.randint(1, 3)) for line in self.statement(depth, pad)]
        self.vars = saved
        return out

    def statement(self, depth: int, pad: str) -> list[str]:
        kind = self.rng.random()
        mutable = [(n, t) for n, t in self.vars if n not in self.fixed]
        if kind < 0.35 or not mutable:
            t = self.rng.choice(self.types)
            self.count += 1
            line = f"{pad}{t} t{self.count} = {self.expr(t, 2)};"
            self.vars.append((f"t{self.count}", t))
            return [line]
        name, t = self.rng.choice(mutable)
        if kind < 0.6:
            sign = self.pick("+=", "-=", "*=", *([] if t == "double" else ["^=", "/=", "%=", ">>=", "<<="]))
            other = self.pick("1", "3", "a") if sign in (">>=", "<<=") else f"({self.expr('int', 1)} | 1)" if sign in ("^=", "/=", "%=") else self.number(1)
            return [f"{pad}{name} {sign} {other};"]
        if kind < 0.7:
            where = self.pick("i0", "i0", "i0", "a") if "i0" in self.fixed and self.inside else self.pick("a", "0", "0")
            return [f"{pad}w[{where}] {self.pick('=', '+=', '^=')} {self.expr('int', 1)};"]
        if depth > 0 and kind < 0.85:
            return [f"{pad}if ({self.test(1)}) {{", *self.block(depth - 1, pad + "    "), f"{pad}}} else {{", *self.block(depth - 1, pad + "    "), f"{pad}}}"]
        if depth > 0 and not self.inside:
            self.inside = True
            self.fixed.add("i0")
            size = "w.length" if self.java else "static_cast<int>(w.size())"
            head = self.pick(f"for (int i0 = 0; i0 < {size}; i0++)", f"for (int i0 = {size} - 1; i0 >= 0; i0--)", "for (int i0 = 0; i0 < (b & 7); i0++)")
            saved = list(self.vars)
            self.vars.append(("i0", "int"))
            body = self.block(depth - 1, pad + "    ")
            leave = [f"{pad}    if ({self.test(1)}) {self.pick('break', 'continue')};"] if self.rng.random() < 0.5 else []
            self.vars = saved
            self.inside = False
            return [f"{pad}{head} {{", *leave, *body, f"{pad}    {name} += w[i0];", f"{pad}}}"]
        return [f"{pad}{name} = {self.expr(t, 2)};"]

    def text(self) -> str:
        self.inside = False
        copy = "int[] w = v.clone();" if self.java else "std::vector<int> w = v;"
        self.count += 1
        lines = [f"    {copy}", f"    double t{self.count} = x;"]
        self.vars.append((f"t{self.count}", "double"))
        for _ in range(self.rng.randint(4, 8)):
            lines += self.statement(2, "    ")
        shown = [f"{self.cast('double', n) if t != 'double' else n}" for n, t in self.vars if n.startswith("t")]
        out = "ArrayList<Double>" if self.java else "std::vector<double>"
        lines += [f"    {f'List<Double> out = new {out}();' if self.java else f'{out} out;'}", *(f"    out.{'add' if self.java else 'push_back'}({s});" for s in shown)]
        size = "w.length" if self.java else "w.size()"
        lines += [f"    for ({'int' if self.java else 'std::size_t'} k = 0; k < {size}; k++) out.{'add' if self.java else 'push_back'}({self.cast('double', 'w[k]')});", "    return out;"]
        if self.java:
            head = "import java.util.*;\npublic final class Samples {\nstatic List<Double> f(int a, int b, long c, double x, int[] v) {"
            return "\n".join([head, *lines, "}", "}", ""])
        head = "#pragma once\n#include <algorithm>\n#include <cmath>\n#include <vector>\nnamespace samples {\ninline std::vector<double> f(int a, int b, long c, double x, unsigned u, const std::vector<int>& v) {"
        return "\n".join([head, *lines, "}", "}", ""])


def one(language: str, seed: int) -> dict[str, Any]:
    text = Program(language, seed).text()
    made = project(language)
    made.config = {"languages": {language: {"root": ".", "files": [FILES[language]]}}}
    made.sources = lambda target, other=None: [{"name": FILES[language], "text": text}]  # type: ignore[method-assign]
    result: dict[str, Any] = {"language": language, "seed": seed}
    with tempfile.TemporaryDirectory() as work:
        try:
            with Runner(made, "f", Path(work)) as runner:
                rng = random.Random(seed)
                cases = [runner.encode([value(rng, t, runner.structs, small=n % 2 == 0) for t in runner.types]) for n in range(INPUTS)]
                problems, _, texts = compare(runner, "old", runner.module, cases)
        except Unsupported as error:
            return result | {"refused": str(error)}
    return result | {"inputs": INPUTS, "different": len(problems), "failures": sum(t.startswith("E:") for t in texts), **({"first": problems[0], "text": text} if problems else {})}


def main() -> int:
    programs = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    jobs = [(language, seed) for seed in range(programs) for language in ("cpp", "java")]
    with ThreadPoolExecutor(4) as pool:
        results = list(pool.map(lambda job: one(*job), jobs))
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text("".join(json.dumps(r) + "\n" for r in results))
    for language in ("cpp", "java"):
        mine = [r for r in results if r["language"] == language]
        ran = [r for r in mine if "inputs" in r]
        print(json.dumps({"language": language, "programs": len(mine), "refused": len(mine) - len(ran), "inputs": sum(r["inputs"] for r in ran),
                          "failures": sum(r["failures"] for r in ran), "different": sum(r["different"] for r in ran)}))  # fmt: skip
    for r in results:
        if r.get("different"):
            print(r["language"], r["seed"], r["first"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
