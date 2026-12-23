// One Omega workflow for the debt run; plain-code agents hand work to Tirion.
import { spawn } from 'node:child_process';
import { appendFileSync, existsSync, mkdirSync, readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';
import { AgentWorkflowRunner, createOmega, defineWorkflow, inputStep, outputStep, tool, toolStep, workflowEdge, workflowLoopEdge } from '@future-agi/omega-core';

const root = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const { values: options, positionals } = parseArgs({ allowPositionals: true, options: {
  limit: { type: 'string', default: '3' }, push: { type: 'boolean', default: false },
  python: { type: 'string', default: 'python3' }, tirion: { type: 'string', default: 'tirion' },
  gh: { type: 'string', default: 'gh' }, base: { type: 'string', default: 'main' },
} });
if (positionals.length !== 1 || !/^\d+$/.test(options.limit) || Number(options.limit) < 1) {
  console.error('usage: node crew/debt.mjs RUN_FOLDER [--limit 3] [--push] [--python PATH] [--tirion COMMAND] [--gh COMMAND] [--base main]');
  process.exit(2);
}
const run = resolve(positionals[0]);
const saves = join(run, 'omega');
mkdirSync(saves, { recursive: true });
const lock = join(saves, 'crew.pid');
const worker = join(saves, 'worker.pid');
const alive = (pid) => {
  try { process.kill(pid, 0); return true; } catch (error) { return error.code === 'EPERM'; }
};
// Exclusive creation also prevents two simultaneous starters from sharing a run.
for (;;) {
  try { writeFileSync(lock, String(process.pid), { flag: 'wx' }); break; }
  catch (error) {
    if (error.code !== 'EEXIST') throw error;
    const holder = Number(readFileSync(lock, 'utf8'));
    if (!holder || alive(holder)) { console.error('another crew holds this run'); process.exit(3); }
    // A killed parent cannot forward signals. Stop its isolated worker group
    // before any checkpoint replay can reset or edit the same worktree.
    if (existsSync(worker)) {
      const pid = Number(readFileSync(worker, 'utf8'));
      if (pid > 1) {
        try { process.kill(-pid, 'SIGKILL'); } catch (error) { if (error.code !== 'ESRCH') throw error; }
      }
      rmSync(worker, { force: true });
    }
    rmSync(lock);
  }
}
process.on('exit', () => {
  if (existsSync(worker)) {
    const pid = Number(readFileSync(worker, 'utf8'));
    if (pid > 1) {
      try { process.kill(-pid, 'SIGKILL'); } catch { /* Worker may already have exited. */ }
    }
    rmSync(worker, { force: true });
  }
  rmSync(lock, { force: true });
});
process.on('SIGINT', () => process.exit(130));
process.on('SIGTERM', () => process.exit(143));
const log = (entry) => {
  const line = JSON.stringify({ at: new Date().toISOString(), pid: process.pid, ...entry });
  appendFileSync(join(run, 'events.jsonl'), `${line}\n`);
  console.log(line);
};
const command = (step) => new Promise((done, fail) => {
  const args = ['-m', 'nightlemma.debt', step, run, '--limit', options.limit, '--python', resolvePython(),
    '--tirion', options.tirion, '--gh', options.gh, '--base', options.base, ...(options.push ? ['--push'] : [])];
  const child = spawn(options.python, args, { detached: true, env: { ...process.env, PYTHONPATH: join(root, 'src') }, stdio: ['ignore', 'pipe', 'pipe'] });
  if (child.pid) writeFileSync(worker, String(child.pid));
  let out = '', err = '';
  child.stdout.on('data', (data) => { out += data; });
  child.stderr.on('data', (data) => { err += data; });
  child.on('error', fail);
  child.on('close', (code) => {
    rmSync(worker, { force: true });
    if (code !== 0) fail(new Error(`${step} failed (${code}): ${err.slice(-1000)}`));
    else { try { done(JSON.parse(out)); } catch (error) { fail(error); } }
  });
});
function resolvePython() { return options.python.includes('/') ? resolve(options.python) : options.python; }
const tools = ['triage', 'fixer', 'checker'].map((name) => tool({
  name, description: { triage: 'Plain code selects open issues.', fixer: 'Tirion fixes one issue.', checker: 'Plain code checks, tests and reads the PR gate.' }[name],
  inputSchema: {}, execute: async () => {
    log({ step: name, event: 'started' });
    const started = Date.now();
    const result = await command(name);
    log({ step: name, ms: Date.now() - started, ...result });
    return result;
  },
}));
const finished = { path: 'output.content.stage', equals: 'done' };
const { workflow } = defineWorkflow({ id: 'debt', name: 'SonarQube debt crew',
  steps: [inputStep(), ...tools.map((t) => toolStep(t.name, t, { arguments: {} })), outputStep('done', { inputFrom: 'nodes' })],
  edges: [workflowEdge('input', 'triage'), workflowEdge('triage', 'fixer', { condition: { ...finished, not: true } }),
    workflowEdge('triage', 'done', { kind: 'fallback' }), workflowEdge('fixer', 'checker'),
    workflowLoopEdge('checker', 'fixer', { id: 'again', until: finished, maxPasses: Number(options.limit) * 5 + 5 }),
    workflowEdge('checker', 'done', { kind: 'fallback' })],
});
const file = join(saves, 'debt.json');
const runner = new AgentWorkflowRunner({ runtime: createOmega({ tools }).runtime,
  maxSupersteps: Number(options.limit) * 20 + 20,
  onEvent: async (event) => {
    if (event.kind !== 'workflow.checkpointed') return;
    writeFileSync(`${file}.tmp`, JSON.stringify(event.checkpoint));
    renameSync(`${file}.tmp`, file);
  },
});
try {
  if (!existsSync(join(saves, 'debt.done'))) {
    let answer;
    if (existsSync(file)) {
      const checkpoint = JSON.parse(readFileSync(file, 'utf8'));
      log({ event: 'resumed', next: checkpoint.nextNodeIds });
      answer = await runner.resume(workflow, { input: checkpoint.state.input }, { checkpoint });
    } else answer = await runner.run(workflow, { input: {} });
    if (answer.status !== 'succeeded') throw new Error(`workflow ${answer.status}`);
    writeFileSync(join(saves, 'debt.done'), new Date().toISOString());
  }
  await command('report');
  log({ event: 'report written' });
} catch (error) {
  log({ event: 'failed', why: error.message });
  process.exitCode = 1;
}
