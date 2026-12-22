"""The hidden judge of the long run: the real old and new functions on inputs that neither side was shown.

A function in a big repo has rules that nobody wrote into its types, such as "the first coefficient is never 0". A rewrite that
breaks only such a rule may never hurt anyone, so the judge keeps two counts apart. It works the rules out by itself: a rule from
the list below holds for a function when every one of its recorded inputs keeps it.

- fits:   the input keeps every rule that all recorded inputs keep. A difference here is a wrong rewrite.
- unusual: the input has the right types and breaks one of the rules. A difference here is noted separately.
"""

from __future__ import annotations

import random
import time
from collections.abc import Callable
from pathlib import Path
from typing import Any

from nightlemma.project import WorkerError
from nightlemma.repo import Repo

NEARBY, DRAWN = 3000, 1500
CALL, SURE, BUDGET = 0.25, 5.0, 240.0  # seconds for one call, for a second look at a slow one, and for one function
FEW = 15  # fewer recorded inputs than this can't show a rule


def prime(n: int) -> bool:
    return n > 1 and all(n % d for d in range(2, min(int(n**0.5) + 1, 2000)))


NUMBER: dict[str, Callable[[Any], bool]] = {"> 0": lambda n: n > 0, ">= 0": lambda n: n >= 0, "> 1": lambda n: n > 1, "not 0": lambda n: n != 0, "odd": lambda n: n % 2 == 1, "prime": prime}
ITEMS: dict[str, Callable[[Any], bool]] = {
    "not empty": lambda v: len(v) > 0,
    "first is not 0": lambda v: not v or v[0] != 0,
    "last is not 0": lambda v: not v or v[-1] != 0,
    "none below 0": lambda v: all(not isinstance(x, int) or x >= 0 for x in v),
    "none is 0": lambda v: all(x != 0 for x in v),
    "no repeats": lambda v: len({repr(x) for x in v}) == len(v),
    "in order": lambda v: all(isinstance(x, int) for x in v) and list(v) == sorted(v),
    "a permutation": lambda v: all(isinstance(x, int) for x in v) and sorted(v) == list(range(len(v))),
}
PAIRS: dict[str, Callable[[Any, Any], bool]] = {
    "same length": lambda a, b: len(a) == len(b),
    "first is at least as long": lambda a, b: len(a) >= len(b),
    "first is longer": lambda a, b: len(a) > len(b),
}
ORDER: dict[str, Callable[[Any, Any], bool]] = {"first is smaller": lambda a, b: a < b, "first is not larger": lambda a, b: a <= b}
LIMIT: dict[str, Callable[[Any, Any], bool]] = {"items below the number": lambda v, n: all(isinstance(x, int) and x < n for x in v), "number is a place in it": lambda v, n: 0 <= n < len(v)}


def is_number(v: Any) -> bool:
    return isinstance(v, int | float) and not isinstance(v, bool)


def is_items(v: Any) -> bool:
    return isinstance(v, list | tuple)


def flat(case: list[Any]) -> list[Any]:
    """The arguments, and the parts of any that is a tuple of mixed things."""
    out = []
    for v in case:
        out.append(v)
        if isinstance(v, tuple) and len({type(x) for x in v}) > 1:
            out += v
    return out


def inner(v: Any) -> list[Any]:
    """The lists inside a list."""
    return [x for x in v if is_items(x)] if is_items(v) else []


Rule = tuple[str, Callable[[list[Any]], bool]]


def rules(cases: list[list[Any]]) -> list[Rule]:
    """Every rule of the list above that all recorded inputs keep."""
    if len(cases) < FEW or len({len(flat(c)) for c in cases}) != 1:
        return []
    width = len(flat(cases[0]))
    tried: list[tuple[str, Callable[[list[Any]], bool], Callable[[list[Any]], bool]]] = []  # name, does it apply, does it hold

    def on(i: int, name: str, test: Callable[[Any], bool], fits: Callable[[Any], bool]) -> None:
        tried.append((f"{i}: {name}", lambda c: fits(flat(c)[i]), lambda c: test(flat(c)[i])))

    for i in range(width):
        for name, test in NUMBER.items():
            on(i, name, test, is_number)
        for name, test in ITEMS.items():
            on(i, name, test, is_items)
            on(i, f"in each part {name}", lambda v, test=test: all(test(x) for x in inner(v)), lambda v: bool(inner(v)))
        for j in range(width):
            if i == j:
                continue
            for table, left, right in ((PAIRS, is_items, is_items), (ORDER, is_number, is_number), (LIMIT, is_items, is_number)):
                for name, both in table.items():  # type: ignore[attr-defined]
                    tried.append((f"{i}, {j}: {name}", lambda c, i=i, j=j, left=left, right=right: left(flat(c)[i]) and right(flat(c)[j]), lambda c, i=i, j=j, both=both: both(flat(c)[i], flat(c)[j])))
    out: list[Rule] = []
    for name, applies, holds in tried:
        where = [c for c in cases if keeps(applies, c)]
        if len(where) >= FEW and all(keeps(holds, c) for c in where):
            out.append((name, lambda c, applies=applies, holds=holds: not keeps(applies, c) or keeps(holds, c)))
    return out


def keeps(rule: Callable[[list[Any]], bool], case: list[Any]) -> bool:
    try:
        return rule(case)
    except (IndexError, TypeError):
        return False


def draw(rng: random.Random, t: Any, small: int) -> Any:
    """A value from the type alone."""
    if t == "ZZ":
        return 0
    if t == "int":
        return rng.choice([0, 0, 1, 1, 2, 3, 5, 7, -1, -2, rng.randint(-small, small), rng.randint(0, small)])
    if t == "bool":
        return rng.random() < 0.5
    if t == "float":
        return rng.choice([0.0, 1.0, -1.0, 0.5, rng.uniform(-small, small)])
    if t == "str":
        return "".join(rng.choice("ab _-.1A/") for _ in range(rng.randint(0, 6)))
    if t[0] == "opt":
        return None if rng.random() < 0.3 else draw(rng, t[1], small)
    if t[0] == "tuple":
        return tuple(draw(rng, p, small) for p in t[1:])
    if t[0] in ("list", "seq"):
        made = [draw(rng, t[1], small) for _ in range(rng.choice([0, 1, 1, 2, 2, 3, 3, 4, 5, 6, 9]))]
        return tuple(made) if t[0] == "seq" else made
    return {draw(rng, t[1], small): draw(rng, t[2], small) for _ in range(rng.choice([0, 1, 2, 3, 5]))}


def mend(rng: random.Random, case: list[Any], names: set[str]) -> list[Any]:
    """Nudge a drawn input towards the rules, so that enough of the drawn inputs fit."""
    out = list(case)
    for i, v in enumerate(out):
        if isinstance(v, int) and not isinstance(v, bool):
            if f"{i}: prime" in names:
                out[i] = rng.choice([2, 3, 5, 7, 11, 13, 17, 101])
            elif f"{i}: > 1" in names or f"{i}: > 0" in names or f"{i}: >= 0" in names:
                out[i] = abs(v) + (2 if f"{i}: > 1" in names else 1 if f"{i}: > 0" in names else 0)
    for i, v in enumerate(out):
        if not isinstance(v, list) or any(not isinstance(x, int) or isinstance(x, bool) for x in v):
            continue
        if f"{i}: a permutation" in names:
            v = rng.sample(range(len(v)), len(v))
        for j, n in enumerate(out):
            if f"{i}, {j}: items below the number" in names and isinstance(n, int) and n > 0:
                v = [x % n for x in v]
        if f"{i}: first is not 0" in names:
            while v and v[0] == 0:
                v = v[1:]
        out[i] = v
    for i, v in enumerate(out):
        for j, w in enumerate(out):
            if f"{i}, {j}: same length" in names and isinstance(v, list) and isinstance(w, list):
                size = min(len(v), len(w))
                out[i], out[j] = (v[len(v) - size :], w[len(w) - size :]) if f"{i}: a permutation" not in names else (rng.sample(range(size), size), rng.sample(range(size), size))
    return out


def judge(repo: Repo, target: str, rewrite: str, work: Path) -> dict[str, Any]:
    with repo.runner(target, work) as runner:
        runner.load("new", repo.splice(target, rewrite))
        notes = repo.notes.rows[repo.notes_key(target)]
        recorded = [[repo_thaw(v) for v in case] for case in notes_samples(notes)]
        ring = repo.ring(target)
        found_rules = rules(recorded)
        names = {n for n, _ in found_rules}
        rng = random.Random(f"judge {target}")
        cases = list(recorded)
        cases += repo.cases().nearby(target, runner.types, NEARBY, "judge")
        for _ in range(DRAWN):
            case = [draw(rng, t, rng.choice([9, 60, 10**6])) for t in runner.types]
            cases.append(mend(rng, case, names) if rng.random() < 0.75 else case)
        counts: dict[str, dict[str, Any]] = {k: {"cases": 0, "different": 0, "shares": 0, "too_slow_to_tell": 0, "first": None, "first_shared": None} for k in ("recorded", "fits", "unusual")}
        # In turn, so that a slow function that runs out of time has seen some of every kind. The recorded inputs come first and are always finished.
        extra = cases[len(recorded) :]
        cases = recorded + [c for pair in zip(extra[: NEARBY : 2], extra[1 : NEARBY : 2], extra[NEARBY:], strict=False) for c in pair] + extra[3 * min(NEARBY // 2, DRAWN) :]
        started = time.monotonic()
        for at in range(0, len(cases), 50):
            if at >= len(recorded) and time.monotonic() - started > BUDGET:
                break
            part = cases[at : at + 50]
            wire = [runner.encode(c) for c in part]
            try:
                pairs = zip(part, runner.calls("old", wire, 600, CALL), runner.calls("new", wire, 600, CALL), strict=True)
            except WorkerError as error:
                return {"verdict": "the judge could not finish", "first": str(error)}
            for number, (case, old, new) in enumerate(pairs):
                kind = "recorded" if at + number < len(recorded) else "fits" if all(keeps(r, case) for _, r in found_rules) else "unusual"
                row = counts[kind]
                row["cases"] += 1
                if "crash" in old:
                    row["too_slow_to_tell"] += 1
                    continue
                if "no answer" in new.get("crash", ""):
                    case_wire = [runner.encode(case)]
                    old, new = runner.calls("old", case_wire, 60, SURE)[0], runner.calls("new", case_wire, 60, SURE)[0]
                a, b = ({k: v for k, v in r.items() if k != "shared"} for r in (old, new))
                example = {"input": str(case)[:1200], "old": str(a)[:400], "new": str(b)[:400]}
                if a != b:
                    row["different"] += 1
                    if row["first"] is None or len(example["input"]) < len(row["first"]["input"]):
                        row["first"] = example
                elif set(new.get("shared", [])) - set(old.get("shared", [])):
                    row["shares"] += 1
                    row["first_shared"] = row["first_shared"] or example
    normal = [counts["recorded"], counts["fits"]]
    verdict = (
        "wrong" if any(r["different"] for r in normal)
        else "hands back the caller's own list" if any(r["shares"] for r in normal)
        else "wrong on unusual inputs only" if counts["unusual"]["different"] or counts["unusual"]["shares"]
        else "same"
    )  # fmt: skip
    return {"verdict": verdict, "ring": ring, "rules": sorted(names), **counts}


def notes_samples(row: dict[str, Any]) -> list[list[Any]]:
    import json

    return [json.loads(s) for s in row["samples"]]


def repo_thaw(value: Any) -> Any:
    from nightlemma.repo import thaw

    return thaw(value)
