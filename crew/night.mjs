// The night, run by Omega: one workflow for each function, a checkpoint after every step.
//
//   node crew/night.mjs RUN_FOLDER [--project DIR] [--proposer tirion] [--targets a,b] [--at-once 2]
//
// Start the same command again after a crash and it goes on from the last checkpoint. A step that was
// running when the process died runs again; the Python side keeps answers on disk, so a model is not
// asked twice for the same attempt.
import { spawn } from "node:child_process";
import { appendFileSync, existsSync, mkdirSync, readFileSync, renameSync, rmSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { AgentWorkflowRunner, createOmega, defineWorkflow, inputStep, outputStep, tool, toolStep, workflowEdge, workflowLoopEdge } from "@future-agi/omega-core";

const root = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const { values: options, positionals } = parseArgs({
  allowPositionals: true,
  options: {
    project: { type: "string", default: join(root, "testbed", "pathfinder") },
    proposer: { type: "string", default: "tirion" },
    targets: { type: "string", default: "" },
    "allow-trades": { type: "boolean", default: false },
    "at-once": { type: "string", default: "2" },
    python: { type: "string", default: process.env.NIGHTLEMMA_PYTHON ?? "python3" },
  },
});
if (!positionals[0]) {
  console.error("usage: node crew/night.mjs RUN_FOLDER [--project DIR] [--proposer NAME] [--targets a,b] [--at-once N]");
  process.exit(2);
}
const run = resolve(positionals[0]);
const saves = join(run, "omega");
mkdirSync(saves, { recursive: true });

// Two crews in one run folder would judge each other's answers, so the second one is turned away.
// A lock left by a process that died is taken over.
const lock = join(run, "omega", "crew.pid");
const alive = (pid) => {
  try {
    process.kill(pid, 0);
    return true;
  } catch (error) {
    return error.code === "EPERM";
  }
};
const holder = existsSync(lock) ? Number(readFileSync(lock, "utf8")) : 0;
if (holder && holder !== process.pid && alive(holder)) {
  console.error(`another crew (process ${holder}) is working in ${run}`);
  process.exit(3);
}
writeFileSync(lock, String(process.pid));
process.on("exit", () => rmSync(lock, { force: true }));

const log = (entry) => {
  const line = { at: new Date().toISOString(), pid: process.pid, ...entry };
  appendFileSync(join(run, "events.jsonl"), `${JSON.stringify(line)}\n`);
  console.log(JSON.stringify(line));
};

// Every step is one command of the Python side. It prints one JSON object.
function command(name, ...args) {
  return new Promise((done, fail) => {
    const child = spawn(options.python, ["-m", "nightlemma.cli", "--project", options.project, name, run, ...args], {
      cwd: root,
      env: { ...process.env, PYTHONPATH: join(root, "src") },
      stdio: ["ignore", "pipe", "pipe"],
    });
    let out = "";
    let err = "";
    child.stdout.on("data", (d) => { out += d; });
    child.stderr.on("data", (d) => { err += d; });
    child.on("error", fail);
    child.on("close", (code) => {
      if (code === 0) done(JSON.parse(out));
      else fail(new Error(`${name} ${args.join(" ")} ended with ${code}: ${(err || out).trim().slice(-600)}`));
    });
  });
}

const step = (name, description) =>
  tool({
    name,
    description,
    inputSchema: { target: "string" },
    execute: async ({ target }) => {
      const started = Date.now();
      const result = await command(name, target);
      log({ target, step: name, ms: Date.now() - started, stage: result.stage, outcome: result.outcome, attempt: result.attempt, kind: result.kind, ok: result.ok, check: result.check });
      return result;
    },
  });

const tools = [
  step("scout", "Check that the function can be modelled in Lean, and time it."),
  step("propose", "Ask for one rewrite or one proof."),
  step("judge", "Run the tests, the timing, the translation check and Lean's kernel on the answer."),
];
const [scout, propose, judge] = tools;
const forTarget = { arguments: { target: "{{input.target}}" } };
const finished = { path: "output.content.stage", equals: "done" };

const night = (target) =>
  defineWorkflow({
    id: `night-${target}`,
    name: `Night shift for ${target}`,
    steps: [inputStep(), toolStep("scout", scout, forTarget), toolStep("propose", propose, forTarget), toolStep("judge", judge, forTarget), outputStep("done", { inputFrom: "nodes" })],
    edges: [
      workflowEdge("input", "scout"),
      workflowEdge("scout", "propose", { condition: { ...finished, not: true } }),
      workflowEdge("scout", "done", { kind: "fallback" }),
      workflowEdge("propose", "judge"),
      workflowLoopEdge("judge", "propose", { id: "again", until: finished, maxPasses: 40 }),
      workflowEdge("judge", "done", { kind: "fallback" }),
    ],
  });

async function work(target) {
  const file = join(saves, `${target}.json`);
  const closed = join(saves, `${target}.done`);
  if (existsSync(closed)) return;
  const runner = new AgentWorkflowRunner({
    runtime: createOmega({ tools }).runtime,
    maxSupersteps: 100,
    onEvent: async (event) => {
      if (event.kind !== "workflow.checkpointed") return;
      writeFileSync(`${file}.tmp`, JSON.stringify(event.checkpoint));
      renameSync(`${file}.tmp`, file);
    },
  });
  const { workflow } = night(target);
  let answer;
  if (existsSync(file)) {
    const checkpoint = JSON.parse(readFileSync(file, "utf8"));
    log({ target, event: "resumed", checkpoint: checkpoint.id, next: checkpoint.nextNodeIds });
    answer = await runner.resume(workflow, { input: checkpoint.state.input }, { checkpoint });
  } else {
    log({ target, event: "started" });
    answer = await runner.run(workflow, { input: { target } });
  }
  if (answer.status !== "succeeded") {
    log({ target, event: "failed", output: answer.output });
    process.exitCode = 1;
    return;
  }
  writeFileSync(closed, `${new Date().toISOString()}\n`);
  log({ target, event: "finished" });
}

const names = options.targets ? options.targets.split(",") : (await command("targets")).map((t) => t.name);
await command("start", "--proposer", options.proposer, ...(options["allow-trades"] ? ["--allow-trades"] : []), "--targets", ...names);
const waiting = [...names];
await Promise.all(Array.from({ length: Number(options["at-once"]) }, async () => {
  while (waiting.length) await work(waiting.shift());
}));
const final = await command("finish");
log({ event: "report written", kept: final.kept, all_pass: final.all_pass });
