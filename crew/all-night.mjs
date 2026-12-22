// Keeps the crew at work for a set number of hours, one pass after another.
//
//   node crew/all-night.mjs RUN_FOLDER --hours 6 [the options of night.mjs]
//
// Each pass starts from the code the last one proved, so gains add up and the proofs chain. Start the
// same command again after a crash: the clock and the finished passes are kept in RUN_FOLDER.
import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";

const crew = dirname(fileURLToPath(import.meta.url));
const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: { hours: { type: "string", default: "6" }, project: { type: "string", default: join(crew, "..", "testbed", "pathfinder") }, proposer: { type: "string" }, targets: { type: "string" }, "at-once": { type: "string" }, python: { type: "string" }, "allow-trades": { type: "boolean" } },
});
const hours = Number(values.hours);
if (!positionals[0] || !(hours > 0)) {
  console.error("usage: node crew/all-night.mjs RUN_FOLDER --hours N [options of night.mjs]");
  process.exit(2);
}
const run = resolve(positionals[0]);
mkdirSync(run, { recursive: true });
const clock = join(run, "started.txt");
if (!existsSync(clock)) writeFileSync(clock, `${new Date().toISOString()}\n`);
const started = Date.parse(readFileSync(clock, "utf8").trim());
const passed = ["proposer", "targets", "at-once", "python"].filter((k) => values[k]).flatMap((k) => [`--${k}`, values[k]]).concat(values["allow-trades"] ? ["--allow-trades"] : []);

const outcomes = (folder) => {
  const { targets } = JSON.parse(readFileSync(join(folder, "run.json"), "utf8"));
  return targets.map((t) => ({ target: t, ...JSON.parse(readFileSync(join(folder, "functions", t, "state.json"), "utf8")) }));
};

const lines = [];
const report = (state) => {
  const spent = ((Date.now() - started) / 3_600_000).toFixed(2);
  writeFileSync(join(run, "ALL_NIGHT.md"), ["# All night", "", `Started ${new Date(started).toISOString()}. ${spent} hours on the clock, ${hours} asked for. ${state}`, "", "| Pass | Kept | Report |", "| --- | --- | --- |", ...lines, ""].join("\n"));
};

let project = resolve(values.project);
for (let pass = 1; ; pass++) {
  const folder = join(run, `pass-${String(pass).padStart(3, "0")}`);
  const finished = existsSync(join(folder, "REPORT.md"));
  if (!finished) {
    if (Date.now() - started >= hours * 3_600_000) break;
    const result = spawnSync(process.execPath, [join(crew, "night.mjs"), folder, "--project", project, ...passed], { stdio: "inherit" });
    if (result.status !== 0) {
      report("Stopped early: a pass failed. Start the same command again to go on.");
      process.exit(1);
    }
  }
  const all = outcomes(folder);
  const kept = all.filter((s) => s.outcome === "proven").map((s) => `\`${s.target}\``);
  lines.push(`| ${pass} | ${kept.join(", ") || "nothing"} | pass-${String(pass).padStart(3, "0")}/REPORT.md |`);
  if (all.every((s) => s.outcome === "stopped")) {
    report(`Stopped early: no answers came (${all[0].why}).`);
    process.exit(1);
  }
  report("Still working.");
  project = join(folder, ".work", "final");
}
report("Done.");
