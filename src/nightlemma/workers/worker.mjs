// Runs real TypeScript functions for the crew, the same way worker.py does for Python.
// Node removes the types when it loads the files, so the code that runs is the code in the repo.
import { createInterface } from "node:readline";
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";
import { join } from "node:path";
import process from "node:process";

const view = new DataView(new ArrayBuffer(8));
const floatHex = (x) => {
  if (x !== x) return "nan";
  view.setFloat64(0, x);
  return view.getBigUint64(0).toString(16).padStart(16, "0");
};
const hexFloat = (text) => {
  if (text === "nan") return NaN;
  view.setBigUint64(0, BigInt(`0x${text}`));
  return view.getFloat64(0);
};
const odd = (value) => ({ odd: String(value) });

function encode(value, t, structs) {
  if (t === "float") return typeof value === "number" ? floatHex(value) : odd(value);
  if (t === "int") return typeof value === "number" && Number.isSafeInteger(value) ? value : odd(value);
  if (t === "bool") return typeof value === "boolean" ? value : odd(value);
  if (t === "str") return typeof value === "string" ? value : odd(value);
  // null and undefined are both "nothing" to the proof, but they are written differently here.
  if (t[0] === "opt") return value === null ? null : value === undefined ? 0 : [encode(value, t[1], structs)];
  if (value === null || value === undefined) return odd(value);
  if (t[0] === "list") return Array.from(value, (v) => encode(v, t[1], structs));
  if (t[0] === "tuple") return value.length === t.length - 1 ? t.slice(1).map((part, i) => encode(value[i], part, structs)) : odd(value);
  if (t[0] === "dict") return [...value].map(([k, v]) => [encode(k, t[1], structs), encode(v, t[2], structs)]);
  const fields = structs[t[1]];
  const names = new Set(fields.map(([f]) => f));
  if (Object.keys(value).some((k) => !names.has(k))) return odd(Object.keys(value));
  return fields.map(([f, ft]) => encode(value[f], ft, structs));
}

function decode(value, t, spec, empty = null) {
  if (t === "float") return hexFloat(value);
  if (typeof t === "string") return value;
  if (t[0] === "opt") return value === null || value === 0 ? empty : decode(value[0], t[1], spec);
  if (t[0] === "list") return value.map((v) => decode(v, t[1], spec));
  if (t[0] === "tuple") return t.slice(1).map((part, i) => decode(value[i], part, spec));
  if (t[0] === "dict") return new Map(value.map(([k, v]) => [decode(k, t[1], spec), decode(v, t[2], spec)]));
  return Object.fromEntries(spec.structs[t[1]].map(([f, ft], i) => [f, decode(value[i], ft, spec, spec.undef.has(`${t[1]}.${f}`) ? undefined : null)]));
}

const failure = (error) => (error instanceof TypeError ? { err: "undef" } : { err: "value" });

async function makeSlot(request) {
  let fn;
  for (const file of request.files) {
    const module = await import(pathToFileURL(join(request.dir, file)).href);
    fn ??= module[request.target];
  }
  if (!fn) throw new Error(`${request.target} is not exported`);
  const spec = { structs: request.structs, undef: new Set(request.undef) };
  const args = (wire) => request.types.map((t, i) => decode(wire[i], t, spec, request.undefParams[i] ? undefined : null));
  const wireOf = (values) => JSON.stringify(request.types.map((t, i) => encode(values[i], t, spec.structs)));
  const call = (wire) => {
    const values = args(wire);
    const before = wireOf(values);
    let result;
    try {
      result = fn(...values);
    } catch (error) {
      return failure(error);
    }
    if (wireOf(values) !== before) return { crash: "the function changed its arguments" };
    return { ok: encode(result, request.ret, spec.structs) };
  };
  return { fn, args, call };
}

async function makeOracle(request) {
  const require = createRequire(join(request.dir, "package.json"));
  const names = Object.keys(request.imports);
  const modules = names.map((n) => require(request.imports[n]));
  const specs = new Map(
    request.externs.map((s) => {
      const unsupported = () => { throw new Error("Unsupported extern pattern: write an imported module.method($1, ...) call"); };
      const open = s.pattern.indexOf("(");
      if (open < 0 || !s.pattern.endsWith(")")) unsupported();
      const path = s.pattern.slice(0, open).trim().split(".").map((part) => part.trim());
      if (path.length < 2 || path.some((part) => !/^[A-Za-z_$][\w$]*$/.test(part)
        || ["constructor", "prototype", "__proto__"].includes(part))) unsupported();
      const index = names.indexOf(path.shift());
      if (index < 0) unsupported();
      let owner = modules[index];
      const method = path.pop();
      for (const part of path) {
        if (!Object.hasOwn(owner, part)) unsupported();
        owner = owner[part];
      }
      if (!Object.hasOwn(owner, method) || typeof owner[method] !== "function") unsupported();
      const body = s.pattern.slice(open + 1, -1).trim();
      const argumentsOf = body === "" ? [] : body.split(",").map((part) => {
        const token = part.trim();
        if (!/^\$[1-9]$/.test(token)) unsupported();
        const argument = Number(token.slice(1)) - 1;
        if (argument >= s.args.length) unsupported();
        return argument;
      });
      return [s.name, { s, f: (...args) => owner[method](...argumentsOf.map((i) => args[i])) }];
    }),
  );
  return (name, wire) => {
    const known = specs.get(name);
    const spec = { structs: {}, undef: new Set() };
    try {
      if (known) return { ok: encode(known.f(...known.s.args.map((t, i) => decode(wire[i], t, spec))), known.s.ret, {}) };
      if (name === "js:") return { ok: String(hexFloat(wire[0])) };
      return { ok: floatHex(Math[name.slice(5)](...wire.map(hexFloat))) };
    } catch (error) {
      return failure(error);
    }
  };
}

// What one call allocates, garbage included, because V8 doesn't say what the peak was. No garbage collection may fall in between.
function memory(old, next, cases) {
  let sink = 0;
  const work = cases.map(([wire]) => [old, next].map((slot) => ({ slot, args: slot.args(wire) })));
  const start = process.hrtime.bigint();
  while (process.hrtime.bigint() - start < 2_000_000_000n) for (const pair of work) for (const { slot, args } of pair) sink += slot.fn(...args) === undefined ? 1 : 0;
  const cost = ({ slot, args }) => {
    const found = [];
    let repeat = 1;
    for (let i = 0; i < 6; i++) {
      globalThis.gc();
      const before = process.memoryUsage().heapUsed;
      for (let r = 0; r < repeat; r++) sink += slot.fn(...args) === undefined ? 1 : 0;
      const used = process.memoryUsage().heapUsed - before;
      if (i > 0) found.push(used / repeat);
      else repeat = Math.max(1, Math.min(1000, Math.floor(8e6 / Math.max(used, 1))));
    }
    return Math.round(Math.min(...found.filter((v) => v >= 0)));
  };
  // The engine compiles a function again now and then, and that changes what it allocates. So go over all inputs a few times and keep the least.
  const passes = [0, 1, 2, 3].map(() => work.map((pair) => pair.map(cost)));
  const peaks = work.map((_, i) => [0, 1].map((s) => Math.min(...passes.map((p) => p[i][s]))));
  return sink < 0 ? {} : { peaks };
}

function bench(old, next, cases, rounds, floorMs, warmMs = 300, fine = 1) {
  const work = [old, next].map((slot) => ({ fn: slot.fn, prepared: cases.map(slot.args) }));
  let sink = 0;
  const once = (index, repeat) => {
    const { fn, prepared } = work[index];
    const start = process.hrtime.bigint();
    for (let r = 0; r < repeat; r++) for (const args of prepared) sink += fn(...args) === undefined ? 1 : 0;
    return Number(process.hrtime.bigint() - start);
  };
  // Let the engine optimise both before anything is measured.
  const warm = process.hrtime.bigint();
  while (process.hrtime.bigint() - warm < BigInt(warmMs) * 1_000_000n) { once(0, 1); once(1, 1); }
  const repeat = Math.max(1, Math.floor((floorMs * 1e6) / Math.max(once(0, 1), once(1, 1), 1)) + 1);
  const samples = [];
  for (let n = 0; n < rounds; n++) {
    const taken = [0, 0];
    for (const index of n % 2 === 0 ? [0, 1] : [1, 0]) taken[index] = Math.floor((once(index, repeat) * fine) / repeat);
    samples.push(taken);
  }
  return sink < 0 ? [] : samples;
}

const slots = {};
let oracle;
for await (const line of createInterface({ input: process.stdin })) {
  const request = JSON.parse(line);
  let reply;
  try {
    let answer = true;
    if (request.op === "load") slots[request.slot] = await makeSlot(request);
    else if (request.op === "oracle") oracle = await makeOracle(request);
    else if (request.op === "calls") answer = request.cases.map((c) => slots[request.slot].call(c));
    else if (request.op === "ask") answer = oracle(request.name, request.args);
    else if (request.op === "memory") answer = memory(slots.old, slots.new, request.cases);
    else answer = bench(slots.old, slots.new, request.cases, request.rounds, request.floor_ms, request.warm_ms, request.fine);
    reply = { answer };
  } catch (error) {
    reply = { error: String(error).slice(0, 600) };
  }
  process.stdout.write(`${JSON.stringify(reply)}\n`);
}
