// Read journals only: no Omega, Python, or model dependency.
import { existsSync, readFileSync, readdirSync } from "node:fs";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";

const { values, positionals } = parseArgs({
  allowPositionals: true,
  options: { once: { type: "boolean", default: false } },
});
if (positionals.length !== 1) {
  console.error("usage: node crew/watch.mjs RUN_FOLDER [--once]");
  process.exit(2);
}
const run = resolve(positionals[0]);
if (!existsSync(run)) {
  console.error("run folder is missing");
  process.exit(2);
}
const offsets = new Map();
const safe = (value) => String(value ?? "missing").replaceAll(/[\r\n\t\x00-\x1f\x7f-\x9f]/g, " ");

function result(e) {
  if (e.event === "resumed") return `resumed from ${(e.next ?? []).join(", ") || "missing step"}`;
  if (e.event) {
    return [e.event, e.why, e.until ? `until ${new Date(e.until).toLocaleTimeString("en-GB", { hour12: false })}` : "",
      e.kept ? `kept: ${e.kept.join(", ") || "nothing"}` : ""].filter(Boolean).join(": ");
  }
  if (["triage", "fixer", "checker"].includes(e.step)) return `${e.stage ?? "step"}: ${e.outcome || "working"}`;
  if (e.outcome === "proven") return "passed: proven by Lean and nanoda";
  if (e.outcome) return `finished: ${e.outcome}`;
  if (e.step === "judge" && e.ok === true && e.stage === "prove") return "passed: now it needs a proof";
  if (e.ok === false) return `refused: ${e.check ?? "check missing"}; next ${e.stage ?? "step missing"}`;
  if (e.step === "propose") return `answer ${e.attempt ?? "missing"}: ${e.kind ?? "kind missing"}`;
  if (e.step === "scout") return `ready: ${e.stage ?? "step missing"}`;
  return `${e.ok === true ? "passed" : "result missing"}: ${e.stage ?? "next step missing"}`;
}

function print(e, pass) {
  const date = new Date(e.at);
  const time = Number.isNaN(date.getTime()) ? "time missing" : date.toLocaleTimeString("en-GB", { hour12: false });
  const elapsed = typeof e.ms === "number" ? `${(e.ms / 1000).toFixed(1)} s` : "";
  const target = e.target ?? (e.pass ? `pass-${String(e.pass).padStart(3, "0")}` : pass || "night");
  const text = [safe(time), safe(target).padEnd(18), safe(e.step ?? "").padEnd(8),
    safe(elapsed).padStart(8), safe(result(e))].join("  ");
  if (process.stdout.isTTY) {
    const colour = e.ok === false || e.event?.includes("failed") ? 31 : e.ok === true || e.outcome === "proven" ? 32 : 36;
    console.log(`\x1b[${colour}m${text}\x1b[0m`);
  } else console.log(text);
}

function scan() {
  const files = [[join(run, "night.jsonl"), ""], [join(run, "events.jsonl"), ""]];
  for (const entry of readdirSync(run, { withFileTypes: true })) {
    if (entry.isDirectory() && /^pass-\d+$/.test(entry.name)) files.push([join(run, entry.name, "events.jsonl"), entry.name]);
  }
  const events = [];
  for (const [file, pass] of files) {
    if (!existsSync(file)) continue;
    const bytes = readFileSync(file);
    let offset = offsets.get(file) ?? 0;
    if (offset > bytes.length) offset = 0;
    // Consume complete lines only, including when a UTF-8 character is split across writes.
    let end;
    while ((end = bytes.indexOf(10, offset)) !== -1) {
      const line = bytes.subarray(offset, end).toString("utf8");
      offset = end + 1;
      if (!line.trim()) continue;
      try {
        events.push({ e: JSON.parse(line), pass });
      } catch {
        console.error(`${file}: invalid event line`);
      }
    }
    offsets.set(file, offset);
  }
  events.sort((a, b) => String(a.e.at).localeCompare(String(b.e.at)));
  for (const { e, pass } of events) print(e, pass);
}
scan();
if (!values.once) setInterval(scan, 200);
