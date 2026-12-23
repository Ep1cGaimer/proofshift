<img src="docs/logo.png" alt="" width="96">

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

## And on a very big codebase?

One AI session went through 60 functions of SymPy and another through 45 of PyTorch, each change building on the last. Then the same changes had to be proven.

| | SymPy, tests only | SymPy, with proof | PyTorch, tests only | PyTorch, with proof |
| --- | --- | --- | --- | --- |
| Changes kept | 47 | 41 | 33 | 32 |
| Wrong on valid inputs | 0 | 0 | 0 | 0 |
| Different on odd inputs, such as a negative modulus | 6 | 0 | 0 | 0 |
| **Same values, but harmful** | 0 | 0 | **1** | **1** |

The AI did not break SymPy without proofs. The side with proofs has none of the six silent changes in behaviour, though it refused those versions because it could not read them, not because Lean found the difference. And one PyTorch change passed every test and its proof and still did harm, because another tool reads that code. Since then, Night Lemma scans for functions whose code something else reads and refuses to change them. That stops this change, and also 26 PyTorch changes that did no harm. It is a plain scan, not a proof, and it can miss a reader. Most functions in both
repos can't be read by Night Lemma at all. See [bench/big/RESULTS.md](bench/big/RESULTS.md).

## No compromises

A speedup that costs memory, or that slows down small inputs, is a trade, and any agent can make those. Night Lemma keeps a change only when it is better or equal on **every** front:

- **Same results:** proven in Lean, for every input.
- **Speed:** faster overall, and not slower at any tested size, empty and tiny ones included.
- **Memory:** no call needs more at its peak at any of those sizes, and nothing stays in memory between calls.
- **Nothing else breaks:** the project's tests pass, and nothing reads the function's code.

The first is a proof. Speed and memory are measurements, on up to 48 sizes and shapes for each function.

The results above were made before this rule. Held against it, **15 of the 41 proven SymPy changes, 4 of the 32 in PyTorch and 16 of the 40 in PathFinder** are better on every front. The rest were trades. See [bench/fronts/RESULTS.md](bench/fronts/RESULTS.md).

## A change for a real project

Under that rule, Night Lemma took `bits2byte` from [pypdf](https://github.com/py-pdf/pypdf), which unpacks two- and four-bit pictures. Its version is about 50 times as fast on a gray picture of 1000x1000, 9% faster on one of 8x8, and never needs more memory, on 185 shapes and on 150 random ones that it hadn't seen. A last check on real PDFs, six Python versions and PyPy found it slower at some sizes on PyPy. The version for the pull request is shorter, proven too, and leaves small pictures as they were.
The whole function is proven the same, its size limit and warning included, for the bit depths that PDF pictures have. Its first version was faster still in places, but slower on small pictures and hungrier, and was refused.
Few PDFs gain from it: of 1,396 real ones, 22 use the function, and 6 of those get at least 1.5 times as fast. Nothing was sent to pypdf. See [the results](bench/pypdf/RESULTS.md) and [the last check](bench/pypdf/CHECK_RESULTS.md).

## Four languages, one gate

| Language | Read by | What the theorem adds |
| --- | --- | --- |
| Python | Python's own parser | |
| TypeScript | the TypeScript compiler | the original never reads past the end of an array |
| C++ | clang | no undefined behaviour, such as signed overflow, where the original had none |
| Java | javac | `int` and `long` wrap around, exceptions stay of the same kind |

PathFinder has no C++ or Java, so those two were tried on ten invented functions, five in each. All ten rewrites were proven, and ten wrong ones
were refused, eight of which pass the tests. See [bench/fleet/RESULTS.md](bench/fleet/RESULTS.md), and [docs/DESIGN.md](docs/DESIGN.md#supported-code) for what each adapter can't read.

## How it works

1. An adapter turns the old and the new function into Lean definitions. Python, TypeScript, C++ and Java have one each.
2. Plain code writes the theorem: for every input, new equals old, errors included.
3. The model writes the proof and gets Lean's errors back until it works or its attempts run out.
4. Lean's kernel checks it, then a second kernel (nanoda) checks it again. `sorry`, new axioms and changed statements are refused.

[Omega](https://www.npmjs.com/package/@future-agi/omega-core) runs one workflow for each function and saves a checkpoint after every step, so a killed night goes on where it stopped.
More in [docs/DESIGN.md](docs/DESIGN.md), including what the proof does **not** cover.

## Set up

You need Linux or macOS, Python 3.11 or later, Node.js 22.18 or later, and about 5 GB of disk for Lean.
For C++ you also need clang++ (18 was used) with the GNU standard library on 64-bit Linux, and for Java a JDK, 17 or later.

```sh
sh scripts/setup.sh
.venv/bin/python -m pytest
```

## Run a night

```sh
# No model: play back recorded answers through the real checks.
node crew/night.mjs runs/demo --python .venv/bin/python --allow-trades --proposer replay:runs/ab/careful-1/proof/functions

# The same for the C++ and Java functions.
node crew/night.mjs runs/fleet --python .venv/bin/python --project testbed/fleet --allow-trades --proposer replay:bench/fleet/answers

# With Tirion, after you have set up a model in it.
node crew/night.mjs runs/tonight --python .venv/bin/python

# For six hours: pass after pass, each one starting from the code the last one proved.
node crew/all-night.mjs runs/six-hours --hours 6 --python .venv/bin/python

# Follow either kind of run in local time; --once prints the existing events and exits.
node crew/watch.mjs runs/six-hours

# Rebuild the whole-night page and cumulative patch from the recorded files.
.venv/bin/python -m nightlemma.cli morning runs/six-hours
```

For an unattended night, add `--wait-for-model 15` to wait 15 minutes when no model answers arrive. Failed passes retry their checkpoints after one minute, up to three tries before moving on from the last good code. Without this option, failures and unanswered passes still stop the night. Add `--pace 5` to start passes at least five minutes apart (default 0). Both options accept fractions of a minute; waits and new passes stop at the hours limit. A running pass may finish after it. Restart the same command to resume, including a pending wait. `night.jsonl` is the append-only history; `ALL_NIGHT.md` lists pass outcomes and UTC start and finish times.

The result is `REPORT.md` and `night.patch` in each pass folder (or the run folder for `night.mjs`). `all-night.mjs` also refreshes `MORNING.md` and a cumulative `night.patch` in the whole-night folder after each pass and at the end, even if a pass fails. A reporting failure is logged and does not stop the crew. The page lists separate per-pass speed measurements, proofs, refusals, missing evidence, waits, failures, restarts, and a UTC timeline. The cumulative patch compares the first pass's input project with the last finished pass's final code; keep those folders available to rebuild it. The SonarQube result is the recorded gate of the last analysis, not a scan of this patch. Nothing is merged for you.

To use it on your own code, copy the layout of `testbed/pathfinder/`: `nightlemma.json` lists files and functions, `externs.json` lists the
library calls to treat as unknown (Python and TypeScript only), and a Python file gives test and timing inputs. Then add `--project YOUR_FOLDER`.

## Fix SonarQube issues overnight

```sh
node crew/debt.mjs /tmp/debt-night --limit 3 --python .venv/bin/python
# Add --push to push debt branches and open PRs; nothing is merged automatically.
node crew/watch.mjs /tmp/debt-night
```

The separate debt crew selects the most severe open issues, one per source file, excluding
`runs/`, `testbed/`, `bench/` and `tests/`. Tirion gets up to three attempts per issue.
Plain code refuses changes outside the issue file, suppressions and diffs over 80 changed lines,
then runs pytest. Local runs end with **passed locally, gate not asked**. With `--push`,
only an OK SonarQube PR gate for the pushed commit means **ready to merge**; a person still reviews
and merges. This is test-and-quality-gate maintenance, not a Lean-proven optimization.

Restart the identical command after a crash to resume its Omega checkpoint. `issues.json`,
`events.jsonl` and `REPORT.md` record selections, skips, attempts and work needing a person.
Options also include `--tirion COMMAND`, `--gh COMMAND` and `--base main`.
SonarQube credentials use `SONAR_TOKEN`; the project and HTTPS host come from
`sonar-project.properties`. No scan or gate result is invented when the service is unreadable.

## SonarQube Cloud

CI runs the tests on every push, then the SonarQube Cloud scan, and fails if the quality gate fails. The scan needs a repository
`SONAR_TOKEN` secret; without it CI skips the scan. Reading a public project's gate and open issues needs no token: the crew
tries anonymously when `SONAR_TOKEN` is unset, or uses the token when set. Unknown or private projects (HTTP 401, 403 or 404)
are reported plainly as no gate read, never as a pass.

The crew saves the gate, total open issue count and up to ten issues in `sonar.json`. After the final-code checks, `REPORT.md`
shows a **SonarQube** section with those issues and matches their file and line against functions changed this night.
Matches use original source lines; the sample is not the complete issue list. If the gate is unread or not OK, the report
starts with a warning that the patch must not be merged yet. An OK gate is for the last analysis of the main branch,
**not for the night's patch**; it does not certify the patch.

1. Import the repository in SonarQube Cloud.
2. Check that the two keys in `sonar-project.properties` match the project.
3. Turn off Automatic Analysis for the project, because the scan runs in CI.
4. Add the token as a repository secret named `SONAR_TOKEN`.

## State of things

- Works, with tests: the four adapters, the theorem, the gate with two kernels, timing, the crew with kill and resume, the reports.
- Run with Tirion as the model: a first try, a run that was killed on purpose and started again, and an unattended run of 6 hours 5 minutes on 23 December. In that one,
  7 of the 11 functions got faster, every change with a proof. For about two of those hours Tirion's usage limit left the crew without answers; it waited and went on
  by itself. Start with [its morning report](runs/night-2026-12-23/MORNING.md); [runs/README.md](runs/README.md) describes every run.
- `crew/debt.mjs` ran on two real SonarQube issues. [One fix](https://github.com/Ep1cGaimer/proofshift/pull/1) passed the gate, and a person merged it.
  [The other](https://github.com/Ep1cGaimer/proofshift/pull/2) was refused three times by the gate, so the crew left it for a person. It is still open.
- The C++ and Java rewrites and proofs were written by the same session that built the adapters. No model has yet been let loose on those two languages.
- Only Linux on x86-64 was tried. The other systems in `scripts/setup.sh` are untested.

## AI tools used

- **Tirion** (Sonar) writes every rewrite and every proof in the crew's own nights. On 23 December it also wrote these parts, test first; their commits end with
  "Written with Tirion": the lock and replay that make a killed crew safe to restart, waiting out model limits, the morning report, the live log (`crew/watch.mjs`),
  reading SonarQube's gate and issues, and the crew that fixes SonarQube issues (`crew/debt.mjs`). [docs/PROMPTS.md](docs/PROMPTS.md) has the prompts.
- **Claude** (Anthropic) wrote most of the earlier code, the tests and these documents, C++ and Java support included, and played the model in all A/B tests. On
  23 December it wrote Tirion's task prompts, reviewed and merged its commits, and started the runs.
- **ElevenLabs** made the voice and the music in the demo video.
- **Codex** (OpenAI) drew the logo and the icons in the demo video. It wrote no code.

## License

[MIT](LICENSE). Lean, Omega, polyline and pydantic have their own licenses.
