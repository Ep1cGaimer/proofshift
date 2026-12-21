# Night Lemma

An overnight crew that speeds up slow functions, and keeps a change only when Lean has checked a proof that it gives the same result on every input.

**No proof, no change.** Tests miss the input nobody thought of. An AI that works alone all night will find that input sooner or
later. Here the AI may write anything, and a proof kernel decides.

Built for the [WeMakeDevs Night Shift hackathon](https://www.wemakedevs.org/hackathons/nightshift).

## Does the proof help? The A/B test

The same crew ran with and without the proof step, on 11 functions from an offline copy of [PathFinder](testbed/pathfinder/CHANGES.md)
(Python and TypeScript), 4 times each. A separate judge then compared every accepted rewrite with the original on about 6,000 inputs.

| | Tests and timing only | With proof |
| --- | --- | --- |
| Accepted | 44 of 44 | 40 of 44 |
| **Wrong** | **2** | **0** |
| Wrong only on infinite or extreme numbers | 5 | 0 |
| Middle speedup | 2.17x | 1.65x |
| Model tokens | 0.80 million | 2.81 million |

Proof costs speed and tokens, and the two wrong rewrites fail only on unusual inputs. The full story, with its limits, is in
[bench/ab/RESULTS.md](bench/ab/RESULTS.md).

## How it works

1. An adapter turns the old and the new function into Lean definitions. Python and TypeScript have one each.
2. Plain code writes the theorem: for every input, new equals old, errors included.
3. The model writes the proof and gets Lean's errors back until it works or its attempts run out.
4. Lean's kernel checks it, then a second kernel (nanoda) checks it again. `sorry`, new axioms and changed statements are refused.

[Omega](https://www.npmjs.com/package/@future-agi/omega-core) runs one workflow for each function and saves a checkpoint after every step, so a killed night goes on where it stopped.
More in [docs/DESIGN.md](docs/DESIGN.md), including what the proof does **not** cover.

## Set up

You need Linux or macOS, Python 3.11 or later, Node.js 22.18 or later, and about 5 GB of disk for Lean.

```sh
sh scripts/setup.sh
.venv/bin/python -m pytest
```

## Run a night

```sh
# No model: play back recorded answers through the real checks.
node crew/night.mjs runs/demo --python .venv/bin/python --proposer replay:runs/ab/careful-1/proof/functions

# With Tirion, after you have set up a model in it.
node crew/night.mjs runs/tonight --python .venv/bin/python

# For six hours: pass after pass, each one starting from the code the last one proved.
node crew/all-night.mjs runs/six-hours --hours 6 --python .venv/bin/python
```

The result is `REPORT.md` and `night.patch` in the run folder. Nothing is merged for you.

To use it on your own code, copy the layout of `testbed/pathfinder/`: `nightlemma.json` lists files and functions, `externs.json` lists the
library calls to treat as unknown, and a Python file gives test and timing inputs. Then add `--project YOUR_FOLDER`.

## SonarQube Cloud

CI runs the tests on every push, then the SonarQube Cloud scan, and fails if the quality gate fails. The morning report reads the
same gate. Until the repository has a `SONAR_TOKEN` secret the scan is skipped, and the report says that no gate was read.

1. Import the repository in SonarQube Cloud.
2. Check that the two keys in `sonar-project.properties` match the project.
3. Turn off Automatic Analysis for the project, because the scan runs in CI.
4. Add the token as a repository secret named `SONAR_TOKEN`.

## State of things

- Works, with tests: both adapters, the theorem, the gate with two kernels, timing, the crew with kill and resume, the report.
- **Not run yet:** Tirion as the model (only the call was tested, against a stand-in), SonarQube, and a real six-hour night.
- Only Linux on x86-64 was tried. The other systems in `scripts/setup.sh` are untested.

## AI tools used

- **Claude** (Anthropic) wrote most of the code, the tests and these documents, and played the model in the A/B test.
- **Tirion** (Sonar) is what the crew calls by default for rewrites and proofs. It has not been used to build this yet. [docs/PROMPTS.md](docs/PROMPTS.md)
  has the prompts for that.

## License

[MIT](LICENSE). Lean, Omega, polyline and pydantic have their own licenses.
