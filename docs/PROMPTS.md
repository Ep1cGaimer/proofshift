# Working on Night Lemma with Tirion

The first version of this code was written by Claude (Anthropic). Since 23 December, Tirion builds it, and the README says who wrote what. Tirion reads `AGENTS.md`
by itself. The prompts it got that day are in [prompts/](prompts/), word for word, in the order of their commits. Section 2 has more parts to build again with it.

## 1. Run the crew with Tirion as the model

Start `tirion` once, choose a model and check that it answers. Then:

```sh
node crew/night.mjs runs/first-tirion --targets latency_summary,score_by_road --python .venv/bin/python
```

This was the first real test of `proposer.py` with Tirion; its log is in `runs/first-tirion`. For C++ and Java, which no model has tried yet:

```sh
node crew/night.mjs runs/first-tirion-fleet --project testbed/fleet --targets prefix_checksums,waitsAtRanks --python .venv/bin/python
```

## 2. Build parts again with Tirion

Each part has tests that say when it is done, so it can be written again from the design. Work on a branch, delete the
file, and give the prompt in plan mode first (`/plan`).

**The gate**

> Read docs/DESIGN.md, sections "The theorem" and "What the gate refuses". src/nightlemma/gate.py is missing. Write it so that every test in
> tests/test_gate.py passes. The interface is in how checks.py and job.py use it. Don't look at the git history. Then try to break your own gate:
> add at least five new ways to cheat to the tests, and fix what gets through.

**The proposer**

> src/nightlemma/proposer.py is missing. Write it so that tests/test_proposer.py passes. Check `tirion help` for the headless flags before you use them.

**The crew**

> crew/night.mjs is missing. Read "One function's night" in docs/DESIGN.md and tests/test_crew.py. Write it with @future-agi/omega-core: one workflow for
> each function, a checkpoint after every step, and a lock so that two crews can't share a run folder. The kill test must pass.

**The Python adapter**

> src/nightlemma/adapters/python.py is missing. ir.py lists the shared form. Write the adapter so that tests/test_adapters.py and
> tests/test_translation.py pass. Refuse everything you can't translate exactly, with a message that says what to write instead.

**The Java front end**

> src/nightlemma/adapters/java/Tree.java is missing. Read "Adding a language" in docs/DESIGN.md, and the small tree that the first lines of
> src/nightlemma/adapters/typed.py describe. Write Tree.java with the compiler's own `com.sun.source` API and no packages. The Java half of tests/test_compiled.py and
> tests/test_fleet.py must pass. Then run bench/fleet/fuzz.py with 100 programs: the number under "different" must be 0.

**The C++ front end**

> src/nightlemma/adapters/cpp.py is missing. It turns clang's JSON syntax tree into the small tree that src/nightlemma/adapters/typed.py describes. Write it so that the C++ half of
> tests/test_compiled.py and tests/test_fleet.py passes, and run bench/fleet/fuzz.py. Check every C++ rule you rely on against cppreference.com, above all the order in which
> operands are worked out.

## 3. Work that is still open

> C++ and Java can't declare outside functions yet. Add them to externs.json by qualified name, as Python has them, through typed.py, both front ends and both workers.
> A function that may throw must say so. Test one that throws and one that doesn't.

> Add `std::accumulate` over a whole vector to src/nightlemma/adapters/cpp.py. The start value sets the type of the sum, so `accumulate(v.begin(), v.end(), 0)` over longs cuts every
> partial sum to an int. Test exactly that against the compiler in tests/samples/cpp/samples.hpp.

> In the A/B test only 10 of 44 first rewrites could be translated (bench/ab/RESULTS.md). Teach the Python adapter two common forms: a method
> stored in a variable (`find = rows.get`), and a repeated list (`[""] * n`). Add a test for each in tests/test_translation.py with odd inputs.

> Comparing strings with `<` is not supported. Add it to ir.py, both adapters, lean.py, interp.py and Core.lean. Python compares code
> points and JavaScript compares UTF-16 units, so they need two operations. Test with characters above U+FFFF.

> Add a lemma to lean/NightLemma/Lemmas.lean for running totals in a dictionary, and use it to prove a rewrite of score_by_road
> that keeps sums instead of lists.

## Rules for any of these

Small commits. After each one: `.venv/bin/python -m pytest`. Never weaken a test, and never edit anything in `runs/`.
