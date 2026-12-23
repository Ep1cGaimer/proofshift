// Run consecutive checkpointed passes; the journal also preserves waits across restarts.
import { spawnSync } from "node:child_process";
import { appendFileSync, existsSync, mkdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

const crew = dirname(fileURLToPath(import.meta.url));
const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: {
    hours: { type: "string", default: "6" },
    project: { type: "string", default: join(crew, "..", "testbed", "pathfinder") },
    proposer: { type: "string" }, targets: { type: "string" },
    "at-once": { type: "string" }, python: { type: "string" },
    "allow-trades": { type: "boolean" },
    "wait-for-model": { type: "string" }, pace: { type: "string", default: "0" },
  },
});
const hours = Number(values.hours);
const pace = Number(values.pace) * 60_000;
const modelWait = values["wait-for-model"] === undefined ? null : Number(values["wait-for-model"]) * 60_000;
if (!positionals[0] || !Number.isFinite(hours) || hours <= 0 || !Number.isFinite(pace) || pace < 0 ||
    (modelWait !== null && (!Number.isFinite(modelWait) || modelWait < 0))) {
  console.error("usage: node crew/all-night.mjs RUN_FOLDER --hours N [--wait-for-model MINUTES] [--pace MINUTES] [options of night.mjs]");
  process.exit(2);
}
const run = resolve(positionals[0]);
mkdirSync(run, { recursive: true });
const clock = join(run, "started.txt");
const resumed = existsSync(clock);
if (!resumed) writeFileSync(clock, `${new Date().toISOString()}\n`);
const started = Date.parse(readFileSync(clock, "utf8").trim());
const end = started + hours * 3_600_000;
const journal = join(run, "night.jsonl");
const records = existsSync(journal) ? readFileSync(journal, "utf8").split("\n").filter(Boolean).map(JSON.parse) : [];
const log = (event, details = {}) => {
  const entry = { at: new Date().toISOString(), event, ...details };
  appendFileSync(journal, `${JSON.stringify(entry)}\n`);
  records.push(entry);
  return entry;
};
const passed = ["proposer", "targets", "at-once", "python"].filter((k) => values[k]).flatMap((k) => [`--${k}`, values[k]]).concat(values["allow-trades"] ? ["--allow-trades"] : []);
const morning = () => {
  const result = spawnSync(values.python ?? process.env.NIGHTLEMMA_PYTHON ?? "python3",
    ["-m", "nightlemma.cli", "morning", run], {
      cwd: join(crew, ".."), env: { ...process.env, PYTHONPATH: join(crew, "..", "src") },
      encoding: "utf8",
    });
  if (result.status !== 0) log("morning failed", {
    why: result.error?.message ?? `exit ${result.status}: ${(result.stderr || result.stdout || "").trim().slice(-600)}`,
  });
};
const outcomes = (folder) => {
  const { targets } = JSON.parse(readFileSync(join(folder, "run.json"), "utf8"));
  return targets.map((target) => ({ target, ...JSON.parse(readFileSync(join(folder, "functions", target, "state.json"), "utf8")) }));
};
const cell = (text) => String(text).replaceAll("|", "\\|").replaceAll(/\r?\n/g, " ");
const report = (state) => {
  const rows = records.filter((e) => ["pass finished", "pass failed"].includes(e.event)).map((e) => {
    const start = records.findLast((s) => s.event === "pass started" && s.pass === e.pass && s.at <= e.at);
    const status = e.event === "pass failed" ? `failed: ${e.why}` : e.stopped.length ? `stopped: ${e.allStopped ? "no answers came " : ""}(${e.stopped.map((s) => `${s.target}: ${s.why}`).join("; ")})` : "finished";
    return `| ${e.pass} | ${(e.kept ?? []).map((t) => `\`${t}\``).join(", ") || "nothing"} | ${e.event === "pass finished" ? `${e.folder}/REPORT.md` : "—"} | ${cell(status)} | ${start?.at ?? ""} | ${e.at} |`;
  });
  writeFileSync(join(run, "ALL_NIGHT.md"), ["# All night", "", `Started ${new Date(started).toISOString()}. ${hours} hours asked for. ${state}`, "", "| Pass | Kept | Report | Status | Started | Finished |", "| --- | --- | --- | --- | --- | --- |", ...rows, ""].join("\n"));
};
const wait = async (why, until, refresh = () => {}) => {
  until = Math.min(until, end);
  if (until <= Date.now()) {
    refresh();
    return;
  }
  // Writing the page must not consume the remaining model-wait interval.
  const remaining = until - Date.now();
  refresh();
  until = Math.min(Date.now() + remaining, end);
  if (until <= Date.now()) return;
  log("waiting", { why, until: new Date(until).toISOString() });
  report(`Waiting: ${why}.`);
  while (Date.now() <= until) await new Promise((done) => setTimeout(done, Math.min(until - Date.now() + 1, 60_000)));
};
log(resumed ? "night resumed" : "night started", { hours });
let project = resolve(values.project);
let exitCode = 0;
let state = "Done.";
for (let pass = 1; ; pass++) {
  const name = `pass-${String(pass).padStart(3, "0")}`;
  const folder = join(run, name);
  let finished = records.find((e) => e.event === "pass finished" && e.pass === pass);
  let failures = records.filter((e) => e.event === "pass failed" && e.pass === pass);
  // REPORT.md is written only by a completed crew, including if we died before journalling it.
  if (!finished && existsSync(join(folder, "REPORT.md"))) {
    const all = outcomes(folder);
    finished = log("pass finished", {
      pass, folder: name, kept: all.filter((s) => s.outcome === "proven").map((s) => s.target),
      stopped: all.filter((s) => s.outcome === "stopped").map((s) => ({ target: s.target, why: s.why })),
      judged: all.reduce((n, s) => n + s.attempts.length, 0),
      allStopped: all.every((s) => s.outcome === "stopped"),
      at: statSync(join(folder, "REPORT.md")).mtime.toISOString(),
    });
  }
  if (finished) {
    if (finished.allStopped) {
      if (modelWait === null) {
        morning();
        exitCode = 1;
        state = "Stopped early: no answers came.";
        break;
      }
      await wait(`no answers came: ${finished.stopped.map((s) => s.why).join("; ")}`, Date.parse(finished.at) + modelWait, morning);
    } else {
      morning();
      project = join(folder, ".work", "final");
    }
    report("Still working.");
    continue;
  }
  if (failures.length >= 3 && modelWait !== null) continue;
  while (true) {
    const lastStart = records.findLast((e) => e.event === "pass started");
    const lastFailure = failures.at(-1);
    if (lastFailure && modelWait !== null) await wait("pass failed; retrying its checkpoints", Date.parse(lastFailure.at) + 60_000);
    if (lastStart && lastStart.pass !== pass) await wait("pace", Date.parse(lastStart.at) + pace);
    if (Date.now() >= end) break;
    log("pass started", { pass, folder: name, project, attempt: failures.length + 1 });
    report("Still working.");
    const result = spawnSync(process.execPath, [join(crew, "night.mjs"), folder, "--project", project, ...passed], { stdio: "inherit" });
    if (result.status === 0) break;
    const failed = log("pass failed", { pass, folder: name, attempt: failures.length + 1, why: result.error?.message ?? `exit ${result.status}, signal ${result.signal ?? "none"}` });
    failures.push(failed);
    report("A pass failed.");
    morning();
    if (modelWait === null) {
      exitCode = 1;
      state = "Stopped early: a pass failed. Start the same command again to go on.";
      break;
    }
    if (failures.length >= 3) break;
  }
  if (exitCode || Date.now() >= end && !existsSync(join(folder, "REPORT.md"))) break;
  // Read the result through the same recovery path, even when this pass ran past the deadline.
  if (existsSync(join(folder, "REPORT.md"))) pass--;
}
log("night finished", { why: state, code: exitCode });
report(state);
morning();
process.exitCode = exitCode;
