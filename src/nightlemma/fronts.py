"""No compromises: a change must not be slower or need more memory at any tested size. The rule is in bench/fronts/PLAN.md.

These are measurements, not proofs. They cover the points of a grid on one machine.
"""

from __future__ import annotations

import ast
import json
import random
import statistics
import sys
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import Any

from .ir import Type, Unsupported
from .project import Runner, WorkerError
from .timing import quiet

TOLERANCE = 0.01  # set by bench/fronts/calibrate.py before any rewrite was measured
POINTS = 48
LADDER = (0, 1, 2, 4, 8, 16, 32)
SLOWEST = 0.25  # seconds for one call
LITERAL = 64  # bytes
# Python and C++ count exactly. The engines of these two give an average over many calls, and two copies of the same code differ by a byte or three.
ROUNDING = {"typescript": 16, "java": 16}

Case = list[Any]


@dataclass
class Point:
    what: str
    case: Case
    domain: str | None = None
    old_ns: int = 0
    new_ns: int = 0
    ratio: float = 0.0
    low: float = 0.0
    times_suspect: int = 0
    old_bytes: int = 0
    new_bytes: int = 0
    slack: int = 0

    @property
    def slower(self) -> bool:
        return self.times_suspect == 3

    @property
    def hungrier(self) -> bool:
        return self.new_bytes > self.old_bytes + self.slack

    def row(self) -> dict[str, Any]:
        return {"what": self.what, "ns": [self.old_ns, self.new_ns], "ratio": self.ratio, "low": self.low, "slower": self.slower, "bytes": [self.old_bytes, self.new_bytes], "hungrier": self.hungrier}


@dataclass
class Fronts:
    points: list[Point] = field(default_factory=list)
    lasting: tuple[int, int] = (0, 0)
    code: tuple[int, int] = (0, 0)
    stays: str = ""

    @property
    def ok(self) -> bool:
        return bool(self.points) and not self.stays and self.lasting[1] <= self.lasting[0] and not any(p.slower or p.hungrier for p in self.points)

    def message(self) -> str:
        """What the model gets to read: the front that failed, and where."""
        if not self.points:
            return "no input could be measured"
        slow, hungry = [p for p in self.points if p.slower], [p for p in self.points if p.hungrier]
        said = []
        if slow:
            worst = sorted(slow, key=lambda p: -p.ratio)[:5]
            said.append(f"SLOWER at {len(slow)} of {len(self.points)} tested inputs. A change may not be slower at any size. The worst:\n" + "\n".join(f"  {p.what}: {time(p.old_ns)} became {time(p.new_ns)}" for p in worst))
        if hungry:
            worst = sorted(hungry, key=lambda p: p.old_bytes - p.new_bytes)[:5]
            said.append(f"MORE MEMORY at {len(hungry)} of {len(self.points)} tested inputs. A call may not need more at its peak than before, at any size. The worst:\n" + "\n".join(f"  {p.what}: {p.old_bytes:,} bytes became {p.new_bytes:,}" for p in worst))
        if self.stays:
            said.append(f"MEMORY THAT STAYS: {self.stays}")
        if self.lasting[1] > self.lasting[0]:
            said.append(f"MEMORY THAT STAYS: {self.lasting[1]:,} bytes are still in use after all calls are over, and {self.lasting[0]:,} with the original")
        if said:
            return "\n".join(said)
        gains = [p.old_ns / max(1, p.new_ns) for p in self.points]
        return f"not slower and no more memory at any of {len(self.points)} tested inputs (speed there {min(gains):.2f} to {max(gains):.2f} times the original's)"

    def as_dict(self) -> dict[str, Any]:
        return {"ok": self.ok, "slower": sum(p.slower for p in self.points), "hungrier": sum(p.hungrier for p in self.points), "tested": len(self.points), "lasting": self.lasting, "code": self.code, "stays": self.stays, "points": [p.row() for p in self.points]}


def time(ns: float) -> str:
    return f"{ns / 1e6:.2f} ms" if ns >= 1e6 else f"{ns / 1e3:.2f} microseconds" if ns >= 1e3 else f"{ns:.0f} ns"


# The grid. It works on values in wire form, so it is the same for every language.


def width(t: Type) -> int:
    """How many characters or items one entry takes in wire form."""
    return 2 if t[1] == "u8" else 1


def is_long(t: Type) -> bool:
    return isinstance(t, list) and t[0] in ("list", "seq", "dict")


def cut(value: Any, t: Type, count: int) -> Any:
    return value[: count * width(t)] if is_long(t) else value


def size(value: Any, t: Type) -> int:
    return len(value) // width(t) if is_long(t) else 0


def describe(case: Case, types: list[Type], names: list[str]) -> str:
    said = []
    for value, t, name in zip(case, types, names, strict=True):
        if t == "ZZ":
            continue
        if is_long(t):
            inner = f" of {max(len(v) for v in value)}" if value and isinstance(t[1], list) and t[1][0] in ("list", "seq") and t[1][1] != "u8" else ""
            said.append(f"{name}: {size(value, t)} {'bytes' if t[1] == 'u8' else 'entries' if t[0] == 'dict' else 'items'}{inner}")
        else:
            text = json.dumps(value)
            said.append(f"{name}={text if len(text) < 30 else text[:27] + '...'}")
    return ", ".join(said)


def spread(cases: list[Case], count: int) -> list[Case]:
    if len(cases) <= count:
        return cases
    return [cases[round(i * (len(cases) - 1) / (count - 1))] for i in range(count)]


def grid(recorded: list[Case], types: list[Type], nearby: list[Case] | None = None) -> list[Case]:
    """Tiny to large, long and short, wide and tall. See the plan for the list."""
    order = sorted(recorded, key=lambda c: (len(json.dumps(c)), json.dumps(c)))
    if not order:
        return []
    made = spread(order, 16)
    longs = [i for i, t in enumerate(types) if is_long(t)]
    for base in (order[-1], order[len(order) // 2]):
        made += [[cut(v, t, n) for v, t in zip(base, types, strict=True)] for n in LADDER]
        if len(longs) > 1:
            made += [[v if i == long else cut(v, t, 1) for i, (v, t) in enumerate(zip(base, types, strict=True))] for long in longs]
    last = order[-1]
    for i in longs:
        inner = types[i][1]
        if is_long(inner) and types[i][0] != "dict" and last[i]:
            row = max(last[i], key=len)
            made += [[*last[:i], [cut(v, inner, 1) for v in last[i]] * 4, *last[i + 1 :]], [*last[:i], [row * 4 if inner[0] != "dict" else row], *last[i + 1 :]]]
    made.append([v * 4 if is_long(t) and t[0] != "dict" else v for v, t in zip(last, types, strict=True)])
    made += spread(nearby or [], 8)
    seen: dict[str, Case] = {}
    for case in made:
        seen.setdefault(json.dumps(case), case)
    return list(seen.values())


# Measuring.


def low_end(samples: list[list[int]], draws: int = 2000) -> tuple[float, float]:
    """The middle of new / old, and the low end of its 99% range."""
    ratios = [new / max(old, 1) for old, new in samples]
    rng = random.Random(0)
    middles = sorted(statistics.median(rng.choices(ratios, k=len(ratios))) for _ in range(draws))
    return round(statistics.median(ratios), 4), round(middles[int(draws * 0.005)], 4)


def usable(runner: Runner, cases: list[Case], domain: str | None) -> list[Case]:
    """Inputs on which the original returns a value in time."""
    taken = runner.trial(cases, SLOWEST, domain)
    return [c for c, ok in zip(cases, taken, strict=True) if ok]


def measure(make: Callable[[], Runner], text: str | None, points: list[Point], tolerance: float) -> None:
    """Fills in the times. `make` starts a fresh process, and `text` is the new file."""

    def round_of(chosen: list[Point], rounds: int, floor_ms: float, first: bool) -> None:
        with make() as runner:
            runner.load("new", text)
            runner.warm([p.case for p in chosen if p.domain is None])
            for point in chosen:
                samples = runner.at_point(point.case, rounds, floor_ms, point.domain)
                middle, low = low_end(samples)
                if first:
                    point.old_ns, point.new_ns, point.ratio, point.low = round(statistics.median(s[0] for s in samples)), round(statistics.median(s[1] for s in samples)), middle, low
                point.times_suspect += low > 1 + tolerance

    with quiet():
        round_of(points, 101, 0.3, True)
        for again in (1, 2):
            suspects = [p for p in points if p.times_suspect == again]
            if suspects:
                round_of(suspects, 201, 0.5, False)


def stays(rewrite: str, original: str, target: str) -> str:
    """Things in the text of a rewrite that would stay in memory between calls."""
    before = {repr(n.value) for n in ast.walk(ast.parse(original)) if isinstance(n, ast.Constant)}
    tree = ast.parse(rewrite)
    docs = {id(f.body[0].value) for f in ast.walk(tree) if isinstance(f, ast.FunctionDef) and isinstance(f.body[0], ast.Expr)}
    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef) and node.name != target:
            for value in [*node.args.defaults, *(d for d in node.args.kw_defaults if d)]:
                if not isinstance(value, ast.Constant):
                    return f"the default value `{ast.unparse(value)[:60]}` of {node.name} is made once and kept"
        if isinstance(node, ast.Constant) and isinstance(node.value, (str, bytes)) and len(node.value) > LITERAL and id(node) not in docs and repr(node.value) not in before:
            return f"a literal of {len(node.value)} {'bytes' if isinstance(node.value, bytes) else 'characters'} is part of the code and stays in memory"
        if isinstance(node, ast.Tuple | ast.List | ast.Set | ast.Dict) and len(ast.unparse(node)) > 4 * LITERAL and all(isinstance(n, ast.Constant | ast.expr_context | ast.Tuple | ast.List | ast.Set | ast.Dict) for n in ast.walk(node)):
            return "a table of constants is part of the code and stays in memory"
    return ""


def code_size(text: str) -> int:
    """What a file's compiled code takes, constants included."""

    def of(code: Any) -> int:
        return sys.getsizeof(code) + sum(of(c) if hasattr(c, "co_code") else sys.getsizeof(c) for c in code.co_consts)

    return of(compile(text, "code", "exec"))


def check(project: Any, target: str, work: Any, text: str | None, rewrite: str | None, tolerance: float | None = None) -> Fronts:
    """`text` is the target's file with the rewrite in it, `rewrite` the rewrite alone. With neither, the original meets a copy of itself."""
    tolerance = TOLERANCE if tolerance is None else tolerance
    out = Fronts()

    def make() -> Runner:
        return project.runner(target, work)

    with make() as runner:
        names = [p for p, _ in next(f for f in runner.module["fns"] if f["name"] == target)["params"]]
        own = getattr(project, "grids", {}).get(target)
        cases = project.cases()
        near = getattr(cases, "nearby", None)
        if own:
            chosen = [runner.encode(c) for c in own()]
        else:
            recorded = [runner.encode(c) for c in [*cases.golden(target), *cases.bench(target)]]
            chosen = grid(recorded, runner.types, [runner.encode(c) for c in near(target, runner.types, 40, "fronts")] if near else None)
        fine = usable(runner, chosen, None)[: None if own else POINTS]
        out.points = [Point(describe(c, runner.types, names), c) for c in fine]
        # A function that only ever gets K = ZZ is replaced as a whole. One that also works in other domains keeps its old code for them, behind a test.
        if getattr(project, "ring", lambda _: None)(target):
            order = sorted(fine, key=lambda c: len(json.dumps(c)))
            out.points += [Point(f"K=QQ, {describe(c, runner.types, names)}", c, "QQ") for c in usable(runner, spread(order, 8), "QQ")]
    if not out.points:
        return out
    if rewrite is not None and project.targets[target]["language"] == "python":
        out.stays = stays(rewrite, project.original(target), target)
    try:
        measure(make, text, out.points, tolerance)
        with project.runner(target, work) as runner:
            runner.load("new", text)
            # In another domain the original's own code runs, so only the time of the extra test counts there.
            inside = [p for p in out.points if p.domain is None]
            found = runner.memory([[p.case, None] for p in inside])
        slack = ROUNDING.get(project.targets[target]["language"], 0)
        for point, (old, new) in zip(inside, found["peaks"], strict=True):
            point.old_bytes, point.new_bytes, point.slack = old, new, slack
        out.lasting = tuple(found.get("lasting", (0, 0)))
        if text is not None and project.targets[target]["language"] == "python":
            file = next(s["text"] for s in project.sources(target) if s["name"] == project.targets[target]["file"])
            out.code = (code_size(file), code_size(text))
    except (WorkerError, Unsupported) as error:
        out.stays = f"it could not be measured: {error}"
    return out
