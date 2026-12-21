// TypeScript to the shared form. Reads a JSON request on stdin, writes the module or a reason on stdout.
// TypeScript 7 no longer ships a parser API for JavaScript programs, so this uses version 6.
import { readFileSync } from "node:fs";
import ts from "typescript";

const K = ts.SyntaxKind;
class Unsupported extends Error {}

const no = (node, message) => {
  const file = node?.getSourceFile?.();
  const line = file ? `line ${file.getLineAndCharacterOfPosition(node.getStart()).line + 1}: ` : "";
  const text = node?.getText ? ` [${node.getText().replace(/\s+/g, " ").slice(0, 80)}]` : "";
  return new Unsupported(line + message + text);
};
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
const isOpt = (t) => Array.isArray(t) && t[0] === "opt";
const isList = (t) => Array.isArray(t) && t[0] === "list";
const show = (t) => (typeof t === "string" ? t : t[0] === "rec" ? t[1] : `${t[0]}[${t.slice(1).map(show).join(", ")}]`);
const bits = (x) => {
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, x);
  return view.getBigUint64(0);
};

const variable = (n, t) => ({ k: "var", n, t });
const none = (t) => ({ k: "none", t: ["opt", t] });
const int = (v) => ({ k: "lit", t: "int", v });
const float = (v) => ({ k: "lit", t: "float", v: { $bits: bits(v).toString() } });
const string = (v) => ({ k: "lit", t: "str", v });
const bool = (v) => ({ k: "lit", t: "bool", v });

const RESULT = {
  iadd: "int", isub: "int", imul: "int", ieq: "bool", ilt: "bool", ile: "bool", ofint: "float",
  fadd: "float", fsub: "float", fmul: "float", fdiv: "float", fneg: "float", fabs: "float",
  feq: "bool", flt: "bool", fle: "bool", seq: "bool", beq: "bool", concat: "str", intstr: "str", join: "str",
  and: "bool", or: "bool", not: "bool", len: "int", dicthas: "bool", dictlen: "int",
};
function op(name, ...as) {
  let t = RESULT[name];
  if (name === "append" || name === "reverse" || name === "slice") t = as[0].t;
  if (name === "jsget") t = as[0].t[1];
  if (name === "range") t = ["list", "int"];
  if (name === "enum") t = ["list", ["tuple", "int", as[0].t[1]]];
  if (name === "dictset") t = as[0].t;
  if (name === "dictget?") t = ["opt", as[0].t[2]];
  if (name === "dictkeys") t = ["list", as[0].t[1]];
  if (name === "dictvalues") t = ["list", as[0].t[2]];
  if (name === "dictitems") t = ["list", ["tuple", as[0].t[1], as[0].t[2]]];
  return { k: "op", op: name, as, t };
}

class Program {
  constructor(sources, externs) {
    this.files = sources.map((s) => ts.createSourceFile(s.name, s.text, ts.ScriptTarget.Latest, true));
    this.externs = externs;
    this.aliases = new Map();
    this.constants = new Map();
    this.functions = new Map();
    this.structs = {};
    this.undef = new Set();
    for (const file of this.files) {
      if (file.parseDiagnostics.length) throw new Unsupported(`syntax error in ${file.fileName}: ${ts.flattenDiagnosticMessageText(file.parseDiagnostics[0].messageText, " ")}`);
      for (const s of file.statements) {
        if (ts.isTypeAliasDeclaration(s)) this.aliases.set(s.name.text, s.type);
        else if (ts.isInterfaceDeclaration(s)) this.aliases.set(s.name.text, s);
        else if (ts.isFunctionDeclaration(s)) this.functions.set(s.name.text, s);
        else if (ts.isVariableStatement(s) && s.declarationList.flags & ts.NodeFlags.Const)
          for (const d of s.declarationList.declarations) if (ts.isIdentifier(d.name)) this.constants.set(d.name.text, d.initializer);
      }
    }
    this.patterns = externs.map((e) => {
      const file = ts.createSourceFile("p.ts", e.pattern.replace(/\$(\d)/g, "__arg$1"), ts.ScriptTarget.Latest, true);
      return file.statements[0].expression;
    });
  }

  extern(node) {
    for (const [i, spec] of this.externs.entries()) {
      const found = [];
      if (this.match(this.patterns[i], node, found)) return { spec, args: found };
    }
    return null;
  }

  match(pattern, node, found) {
    if (ts.isIdentifier(pattern) && pattern.text.startsWith("__arg")) {
      found[Number(pattern.text.slice(5)) - 1] = node;
      return !ts.isSpreadElement(node);
    }
    if (pattern.kind !== node.kind) return false;
    if (ts.isIdentifier(pattern) || ts.isLiteralExpression(pattern)) return pattern.text === node.text;
    const a = [];
    const b = [];
    ts.forEachChild(pattern, (c) => { a.push(c); });
    ts.forEachChild(node, (c) => { b.push(c); });
    return a.length === b.length && a.every((c, i) => this.match(c, b[i], found));
  }

  // A type node, as [type, may it be undefined?]. `hint` names object types that have no name.
  type(node, hint) {
    if (!node) throw new Unsupported("every parameter, return value and empty array needs a type");
    if (ts.isParenthesizedTypeNode(node)) return this.type(node.type, hint);
    if (node.kind === K.NumberKeyword) return "float";
    if (node.kind === K.StringKeyword) return "str";
    if (node.kind === K.BooleanKeyword) return "bool";
    if (node.kind === K.BigIntKeyword) return "int";
    if (ts.isLiteralTypeNode(node) && ts.isStringLiteral(node.literal)) return "str";
    if (ts.isTypeOperatorNode(node)) return this.type(node.type, hint);
    if (ts.isArrayTypeNode(node)) return ["list", this.type(node.elementType, `${hint}_item`)];
    if (ts.isTupleTypeNode(node)) return ["tuple", ...node.elements.map((e, i) => this.type(ts.isNamedTupleMember(e) ? e.type : e, `${hint}_${i}`))];
    if (ts.isUnionTypeNode(node)) {
      const empty = (t) => t.kind === K.UndefinedKeyword || (ts.isLiteralTypeNode(t) && t.literal.kind === K.NullKeyword);
      const kinds = node.types.filter((t) => !empty(t)).map((t) => this.type(t, hint));
      if (!kinds.length || !kinds.every((t) => same(t, kinds[0]))) throw no(node, "this union type is not supported");
      return kinds.length < node.types.length && !isOpt(kinds[0]) ? ["opt", kinds[0]] : kinds[0];
    }
    if (ts.isTypeLiteralNode(node)) return this.record(hint, node.members);
    if (ts.isTypeReferenceNode(node)) {
      const name = node.typeName.getText();
      if ((name === "Array" || name === "ReadonlyArray") && node.typeArguments?.length === 1) return ["list", this.type(node.typeArguments[0], `${hint}_item`)];
      if (name === "Map" && node.typeArguments?.length === 2) {
        const key = this.type(node.typeArguments[0], hint);
        if (key !== "str" && key !== "int") throw no(node, "Map keys must be string or bigint");
        return ["dict", key, this.type(node.typeArguments[1], hint)];
      }
      const target = this.aliases.get(name);
      if (target) {
        if (ts.isTypeLiteralNode(target) || ts.isInterfaceDeclaration(target)) return this.record(name, target.members);
        return this.type(target, name);
      }
    }
    throw no(node, "this type is not supported");
  }

  allowsUndefined(node) {
    return Boolean(node) && ts.isUnionTypeNode(node) && node.types.some((t) => t.kind === K.UndefinedKeyword);
  }

  record(name, members) {
    if (!this.structs[name]) {
      const fields = [];
      this.structs[name] = fields;
      for (const m of members) {
        if (!ts.isPropertySignature(m)) throw no(m, "only plain fields are supported");
        const field = m.name.getText();
        let t = this.type(m.type, `${name}_${field}`);
        if (m.questionToken && !isOpt(t)) t = ["opt", t];
        if (m.questionToken || this.allowsUndefined(m.type)) this.undef.add(`${name}.${field}`);
        fields.push([field, t]);
      }
    }
    return ["rec", name];
  }

  signature(node) {
    const params = node.parameters.map((p) => {
      if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken) throw no(p, "only plain parameters are supported");
      let t = this.type(p.type, `${node.name.text}_${p.name.text}`);
      if (p.questionToken && !isOpt(t)) t = ["opt", t];
      return [p.name.text, t, Boolean(p.questionToken) || this.allowsUndefined(p.type)];
    });
    return { params, ret: this.type(node.type, `${node.name.text}_result`) };
  }

  translate(target) {
    const done = new Map();
    const active = [];
    const visit = (name) => {
      if (done.has(name)) return done.get(name);
      if (active.includes(name)) throw new Unsupported(`${name} calls itself; recursion is not supported yet`);
      const node = this.functions.get(name);
      if (!node) throw new Unsupported(`${name} is not a function in this file, a known outside function or a supported built-in`);
      active.push(name);
      const made = new Function_(this, node, visit).build();
      active.pop();
      done.set(name, made);
      return made;
    };
    visit(target);
    const externs = Object.fromEntries(this.externs.map((e) => [e.name, { args: e.args, ret: e.ret, raises: e.raises }]));
    const last = done.get(target);
    return { lang: "typescript", target, structs: this.structs, undef: [...this.undef], undefParams: last.undefParams, externs, fns: [...done.values()].map(({ undefParams, ...f }) => f) };
  }
}

class Function_ {
  constructor(program, node, visit) {
    this.p = program;
    this.node = node;
    this.visit = visit;
    this.count = 0;
  }

  fresh(hint) {
    this.count += 1;
    return `${hint}'${this.count}`;
  }

  build() {
    const node = this.node;
    if (node.asteriskToken || node.modifiers?.some((m) => m.kind === K.AsyncKeyword) || node.typeParameters) throw no(node.name, "async, generator and generic functions are not supported");
    const { params, ret } = this.p.signature(node);
    this.ret = ret;
    this.checkSharing(node, params.map(([n]) => n));
    const env = { types: new Map(params.map(([n, t]) => [n, t])), narrow: new Map(), fixed: new Set() };
    const [body, after] = this.block(node.body.statements, env);
    if (after) throw no(node.name, "every path must end in return");
    return { name: node.name.text, params: params.map(([n, t]) => [n, t]), ret, body, undefParams: params.map(([, , u]) => u) };
  }

  bind(env, name, t) {
    const types = new Map(env.types).set(name, t);
    const narrow = new Map([...env.narrow].filter(([key]) => !new RegExp(`(^|[^\\w$.])${name.replace(/[$']/g, "\\$&")}($|[^\\w$'])`).test(key)));
    return { ...env, types, narrow };
  }

  narrowed(env, node, value) {
    return { ...env, narrow: new Map(env.narrow).set(this.plain(node).getText(), value) };
  }

  plain(node) {
    while (ts.isParenthesizedExpression(node) || ts.isAsExpression(node) || ts.isNonNullExpression(node) || ts.isSatisfiesExpression(node)) node = node.expression;
    return node;
  }

  // Statements

  block(statements, env) {
    const out = [];
    for (const [i, s] of statements.entries()) {
      const [made, after] = this.statement(s, env);
      out.push(...made);
      if (!after) {
        if (i + 1 < statements.length) throw no(statements[i + 1], "this can never run");
        return [out, null];
      }
      env = after;
    }
    return [out, env];
  }

  inner(node, env) {
    return this.block(ts.isBlock(node) ? node.statements : [node], env);
  }

  statement(node, env) {
    if (ts.isReturnStatement(node)) {
      if (!node.expression) throw no(node, "return needs a value");
      return [[{ s: "ret", e: this.expr(node.expression, env, this.ret) }], null];
    }
    if (ts.isContinueStatement(node) && !node.label) return [[{ s: "cont" }], null];
    if (ts.isBreakStatement(node) && !node.label) return [[{ s: "break" }], null];
    if (ts.isVariableStatement(node)) {
      if (!(node.declarationList.flags & (ts.NodeFlags.Const | ts.NodeFlags.Let))) throw no(node, "use let or const");
      const out = [];
      for (const d of node.declarationList.declarations) {
        if (!d.initializer) throw no(d, "give the variable a value here");
        const want = d.type ? this.p.type(d.type, this.fresh("local")) : undefined;
        let value = this.expr(d.initializer, env, want);
        // A plain number variable is a JavaScript number, whatever its first value.
        if (value.t === "int" && !want) value = this.fit(value, "float", d);
        const [made, next] = this.assign(d.name, value, env, true);
        out.push(...made);
        env = next;
      }
      return [out, env];
    }
    if (ts.isExpressionStatement(node)) return this.effect(this.plain(node.expression), env);
    if (ts.isIfStatement(node)) {
      const ends = [];
      const run = (side) => (e) => {
        if (!side) {
          ends.push(e);
          return [];
        }
        const [made, after] = this.inner(side, e);
        ends.push(after);
        return made;
      };
      const made = this.branch(node.expression, env, run(node.thenStatement), run(node.elseStatement), true);
      const alive = ends.filter(Boolean);
      if (!alive.length) return [made, null];
      const narrow = new Map([...alive[0].narrow].filter(([k, v]) => alive.every((e) => same(e.narrow.get(k), v))));
      return [made, { ...env, narrow }];
    }
    if (ts.isForOfStatement(node)) {
      const source = this.list(node.expression, env);
      return this.loop(node, node.initializer.declarations[0].name, source, env);
    }
    if (ts.isForStatement(node)) return this.counting(node, env);
    if (ts.isBlock(node)) {
      const [made, after] = this.block(node.statements, env);
      return [made, after && { ...env, narrow: after.narrow }];
    }
    throw no(node, `${K[node.kind]} is not supported`);
  }

  assign(target, value, env, declare = false) {
    if (ts.isIdentifier(target)) {
      const name = target.text;
      if (declare && env.types.has(name)) throw no(target, "this name is already used; pick another");
      if (!declare && !env.types.has(name)) throw no(target, "unknown variable");
      if (!declare && env.fixed.has(name)) throw no(target, "a loop counter can't be changed inside the loop");
      if (!declare) value = this.fit(value, env.types.get(name), target);
      return [[{ s: "let", n: name, e: value }], this.bind(env, name, value.t)];
    }
    if (ts.isArrayBindingPattern(target)) {
      if (value.t[0] !== "tuple") throw no(target, "only pairs and other fixed tuples can be unpacked");
      const name = this.fresh("tup");
      const out = [{ s: "let", n: name, e: value }];
      env = this.bind(env, name, value.t);
      for (const [i, e] of target.elements.entries()) {
        if (ts.isOmittedExpression(e)) continue;
        if (e.dotDotDotToken || e.initializer || i + 1 >= value.t.length) throw no(e, "this pattern is not supported");
        const [made, next] = this.assign(e.name, { k: "proj", e: variable(name, value.t), i, t: value.t[i + 1] }, env, true);
        out.push(...made);
        env = next;
      }
      return [out, env];
    }
    throw no(target, "this pattern is not supported");
  }

  loop(node, target, source, env) {
    const element = source.t[1];
    let name;
    let pre = [];
    let inside;
    if (ts.isIdentifier(target)) {
      name = target.text;
      if (env.types.has(name)) throw no(target, "this name is already used; pick another");
      inside = this.bind(env, name, element);
    } else {
      name = this.fresh("item");
      [pre, inside] = this.assign(target, variable(name, element), this.bind(env, name, element), true);
    }
    const [body] = this.inner(node.statement, inside);
    return [[{ s: "for", x: name, src: source, body: [...pre, ...body] }], this.afterLoop(node, env)];
  }

  afterLoop(node, env) {
    for (const name of [...env.types.keys()]) if (this.changes(node).has(name)) env = this.bind(env, name, env.types.get(name));
    return env;
  }

  // for (let i = a; i < b; i++), with a limit that the loop does not change.
  counting(node, env) {
    const d = node.initializer && ts.isVariableDeclarationList(node.initializer) && node.initializer.declarations.length === 1 ? node.initializer.declarations[0] : null;
    const c = node.condition;
    const step = node.incrementor;
    const plus = step && ((ts.isPostfixUnaryExpression(step) || ts.isPrefixUnaryExpression(step)) && step.operator === K.PlusPlusToken ? step.operand.getText() : ts.isBinaryExpression(step) && step.operatorToken.kind === K.PlusEqualsToken && step.right.getText() === "1" ? step.left.getText() : null);
    const name = d?.name.getText();
    if (!d || !c || !ts.isBinaryExpression(c) || c.left.getText() !== name || plus !== name || ![K.LessThanToken, K.LessThanEqualsToken].includes(c.operatorToken.kind)) throw no(node, "only `for (let i = a; i < b; i++)` is supported");
    const changed = this.changes(node.statement);
    const reads = new Set();
    const look = (n) => {
      if (ts.isIdentifier(n)) reads.add(n.text);
      ts.forEachChild(n, look);
    };
    look(c.right);
    if (changed.has(name) || [...reads].some((r) => changed.has(r))) throw no(node, "the loop must not change its own counter or limit");
    const from = this.expr(d.initializer, env, "int");
    let to = this.expr(c.right, env, "int");
    if (c.operatorToken.kind === K.LessThanEqualsToken) to = op("iadd", to, int(1));
    const [made, after] = this.loop(node, d.name, op("range", from, to), { ...env, fixed: new Set(env.fixed).add(name) });
    return [made, { ...after, fixed: env.fixed }];
  }

  // Names a piece of code assigns or changes in place.
  changes(node) {
    const found = new Set();
    const look = (n) => {
      if (ts.isBinaryExpression(n) && n.operatorToken.kind >= K.FirstAssignment && n.operatorToken.kind <= K.LastAssignment) found.add(this.root(n.left));
      if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && [K.PlusPlusToken, K.MinusMinusToken].includes(n.operator)) found.add(this.root(n.operand));
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ["push", "set", "sort", "reverse", "splice", "pop", "shift", "unshift", "fill", "delete", "clear"].includes(n.expression.name.text)) found.add(this.root(n.expression.expression));
      ts.forEachChild(n, look);
    };
    look(node);
    return found;
  }

  root(node) {
    while (!ts.isIdentifier(node)) {
      if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node) || ts.isCallExpression(node) || ts.isNonNullExpression(node) || ts.isParenthesizedExpression(node)) node = node.expression;
      else return "?";
    }
    return node.text;
  }

  effect(node, env) {
    if (ts.isBinaryExpression(node) && ts.isIdentifier(node.left)) {
      const kind = node.operatorToken.kind;
      const name = node.left.text;
      const want = env.types.get(name);
      if (kind === K.EqualsToken) return this.assign(node.left, this.expr(node.right, env, want), env);
      const plain = { [K.PlusEqualsToken]: K.PlusToken, [K.MinusEqualsToken]: K.MinusToken, [K.AsteriskEqualsToken]: K.AsteriskToken, [K.SlashEqualsToken]: K.SlashToken }[kind];
      if (plain) return this.assign(node.left, this.arithmetic(plain, this.expr(node.left, env), this.expr(node.right, env), node), env);
    }
    if ((ts.isPostfixUnaryExpression(node) || ts.isPrefixUnaryExpression(node)) && ts.isIdentifier(node.operand)) {
      const kind = node.operator === K.PlusPlusToken ? K.PlusToken : node.operator === K.MinusMinusToken ? K.MinusToken : null;
      if (kind) return this.assign(node.operand, this.arithmetic(kind, this.expr(node.operand, env), int(1), node), env);
    }
    if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) && ts.isIdentifier(node.expression.expression)) {
      const name = node.expression.expression.text;
      const t = env.types.get(name);
      const method = node.expression.name.text;
      if (isList(t) && method === "push") {
        let value = variable(name, t);
        for (const a of node.arguments)
          value = op("append", value, ts.isSpreadElement(a) ? this.fit(this.list(a.expression, env, t), t, a) : { k: "list", es: [this.expr(a, env, t[1])], t });
        return [[{ s: "let", n: name, e: value }], this.bind(env, name, t)];
      }
      if (t?.[0] === "dict" && method === "set" && node.arguments.length === 2)
        return [[{ s: "let", n: name, e: op("dictset", variable(name, t), this.expr(node.arguments[0], env, t[1]), this.expr(node.arguments[1], env, t[2])) }], this.bind(env, name, t)];
      if (isList(t) && method === "forEach" && node.arguments.length === 1) {
        const f = node.arguments[0];
        if (!ts.isArrowFunction(f) || f.parameters.length !== 1) throw no(node, "forEach needs an arrow function with one parameter");
        const early = (n) => ts.isReturnStatement(n) || Boolean(ts.forEachChild(n, early));
        if (early(f.body)) throw no(node, "return inside forEach is not supported; use for...of");
        const body = ts.isBlock(f.body) ? f.body : ts.factory.createBlock([]);
        if (!ts.isBlock(f.body)) throw no(node, "forEach needs a block body");
        return this.loop({ statement: body, __proto__: node }, f.parameters[0].name, variable(name, t), env);
      }
    }
    throw no(node, "this statement is not supported; use =, +=, ++, push or Map.set on a local variable");
  }

  // Conditions

  testsOption(node, env) {
    node = this.plain(node);
    if (ts.isPrefixUnaryExpression(node) && node.operator === K.ExclamationToken) return this.testsOption(node.operand, env);
    if (ts.isBinaryExpression(node)) {
      const kind = node.operatorToken.kind;
      if (kind === K.AmpersandAmpersandToken || kind === K.BarBarToken) return this.testsOption(node.left, env) || this.testsOption(node.right, env);
      return this.emptyTest(node) !== null;
    }
    if (ts.isIdentifier(node) || ts.isPropertyAccessExpression(node)) return isOpt(this.expr(node, env).t);
    return false;
  }

  // `x == null` and friends, as [the tested expression, true when the test is "is empty"].
  emptyTest(node) {
    if (!ts.isBinaryExpression(node)) return null;
    const kind = node.operatorToken.kind;
    const loose = kind === K.EqualsEqualsToken || kind === K.ExclamationEqualsToken;
    const strict = kind === K.EqualsEqualsEqualsToken || kind === K.ExclamationEqualsEqualsToken;
    if (!loose && !strict) return null;
    const right = this.plain(node.right);
    const empty = right.kind === K.NullKeyword || (ts.isIdentifier(right) && right.text === "undefined");
    if (!empty) return null;
    return [node.left, kind === K.EqualsEqualsToken || kind === K.EqualsEqualsEqualsToken, strict ? right.getText() : null];
  }

  // Which empty values the declared type allows: "null", "undefined", or both.
  emptyKinds(node, env) {
    node = this.plain(node);
    if (ts.isIdentifier(node)) {
      const parameter = this.node.parameters.find((q) => q.name.getText() === node.text);
      if (parameter) {
        const text = parameter.type?.getText() ?? "";
        return [...(/\bnull\b/.test(text) ? ["null"] : []), ...(parameter.questionToken || /\bundefined\b/.test(text) ? ["undefined"] : [])];
      }
    }
    if (ts.isPropertyAccessExpression(node) && !node.questionDotToken) {
      const t = this.expr(node.expression, env).t;
      if (t[0] === "rec") return this.p.undef.has(`${t[1]}.${node.name.text}`) ? ["undefined"] : ["null"];
    }
    return ["null", "undefined"];
  }

  branch(test, env, yes, other, statement) {
    test = this.plain(test);
    const make = (kind, parts) => (statement ? [{ s: kind, ...parts }] : { k: kind, ...parts, t: (parts.some ?? parts.a).t });
    if (this.testsOption(test, env)) {
      if (ts.isPrefixUnaryExpression(test)) return this.branch(test.operand, env, other, yes, statement);
      if (ts.isBinaryExpression(test) && test.operatorToken.kind === K.AmpersandAmpersandToken) return this.branch(test.left, env, (e) => this.branch(test.right, e, yes, other, statement), other, statement);
      if (ts.isBinaryExpression(test) && test.operatorToken.kind === K.BarBarToken) return this.branch(test.left, env, yes, (e) => this.branch(test.right, e, yes, other, statement), statement);
      const found = this.emptyTest(test);
      const subject = found ? found[0] : test;
      const value = this.expr(subject, env);
      if (!isOpt(value.t)) return found[1] ? other(env) : yes(env);
      if (found?.[2]) {
        const kinds = this.emptyKinds(subject, env);
        if (kinds.length !== 1 || kinds[0] !== found[2]) throw no(test, "use == null here, which covers both null and undefined");
      }
      const name = this.fresh("got");
      const inside = this.narrowed(this.bind(env, name, value.t[1]), subject, variable(name, value.t[1]));
      const [some, empty] = found?.[1] ? [other, yes] : [yes, other];
      let full = null;
      if (!found) {
        const truth = this.truth(variable(name, value.t[1]), test);
        full = truth ? make("if", { c: truth, a: yes(inside), b: other(env) }) : yes(inside);
      } else full = some(inside);
      const rest = empty(env);
      return statement ? [{ s: "match", e: value, v: name, a: full, b: rest }] : { k: "match", e: value, v: name, some: full, none: rest, t: full.t };
    }
    return make("if", { c: this.condition(test, env), a: yes(env), b: other(env) });
  }

  truth(value, node) {
    const t = value.t;
    if (t === "bool") return value;
    if (t === "int") return op("not", op("ieq", value, int(0)));
    if (t === "str") return op("not", op("seq", value, string("")));
    // NaN is false in JavaScript, and so is zero.
    if (t === "float") return op("and", op("not", op("feq", value, float(0))), op("feq", value, value));
    if (["rec", "list", "tuple", "dict"].includes(t[0])) return null;
    throw no(node, `can't use ${show(t)} as a condition`);
  }

  condition(node, env) {
    node = this.plain(node);
    if (this.testsOption(node, env)) return this.branch(node, env, () => bool(true), () => bool(false), false);
    if (ts.isPrefixUnaryExpression(node) && node.operator === K.ExclamationToken) return op("not", this.condition(node.operand, env));
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === K.AmpersandAmpersandToken) return op("and", this.condition(node.left, env), this.condition(node.right, env));
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === K.BarBarToken) return op("or", this.condition(node.left, env), this.condition(node.right, env));
    const value = this.expr(node, env);
    return this.truth(value, node) ?? bool(true);
  }

  // Expressions

  expr(node, env, want) {
    const value = this.raw(this.plain(node), env, want);
    return want === undefined ? value : this.fit(value, want, node);
  }

  fit(value, want, node) {
    if (same(value.t, want)) return value;
    if (want === "float" && value.t === "int") return value.k === "lit" ? float(value.v) : op("ofint", value);
    if (isOpt(want)) {
      if (value.k === "none") return none(want[1]);
      if (!isOpt(value.t)) return { k: "some", e: this.fit(value, want[1], node), t: want };
    }
    throw no(node, `expected ${show(want)}, got ${show(value.t)}`);
  }

  arithmetic(kind, a, b, node) {
    if (kind === K.PlusToken && (a.t === "str" || b.t === "str")) return op("concat", this.text(a, node), this.text(b, node));
    const name = { [K.PlusToken]: "add", [K.MinusToken]: "sub", [K.AsteriskToken]: "mul", [K.SlashToken]: "div" }[kind];
    if (!name) throw no(node, "this operator is not supported");
    if (a.t === "int" && b.t === "int" && name !== "div") return op(`i${name}`, a, b);
    return op(`f${name}`, this.fit(a, "float", node), this.fit(b, "float", node));
  }

  text(value, node) {
    if (value.t === "str") return value;
    if (value.t === "int") return op("intstr", value);
    if (value.t === "float") return { k: "fmt", n: "js:", as: [value], t: "str" };
    throw no(node, `can't turn ${show(value.t)} into text`);
  }

  raw(node, env, want) {
    const known = env.narrow.get(node.getText());
    if (known) return known;
    const found = this.p.extern(node);
    if (found) return { k: "ext", n: found.spec.name, as: found.args.map((a, i) => this.expr(a, env, found.spec.args[i])), t: found.spec.ret };
    if (ts.isNumericLiteral(node)) {
      const v = Number(node.text);
      return Number.isSafeInteger(v) && !/[.eE]/.test(node.getText()) ? int(v) : float(v);
    }
    if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) return string(node.text);
    if (node.kind === K.TrueKeyword || node.kind === K.FalseKeyword) return bool(node.kind === K.TrueKeyword);
    if (node.kind === K.NullKeyword) return none(isOpt(want) ? want[1] : "?");
    if (ts.isIdentifier(node)) {
      if (node.text === "undefined") return none(isOpt(want) ? want[1] : "?");
      if (node.text === "Infinity") return float(Infinity);
      const t = env.types.get(node.text);
      if (t) return variable(node.text, t);
      throw no(node, "unknown name");
    }
    if (ts.isTemplateExpression(node)) {
      const parts = [string(node.head.text)];
      for (const span of node.templateSpans) parts.push(this.text(this.expr(span.expression, env), span), string(span.literal.text));
      return parts.filter((x) => !(x.k === "lit" && x.v === "")).reduceRight((rest, x) => (rest ? op("concat", x, rest) : x), null) ?? string("");
    }
    if (ts.isPrefixUnaryExpression(node)) {
      if (node.operator === K.ExclamationToken) return this.condition(node, env);
      const value = this.expr(node.operand, env);
      if (node.operator === K.MinusToken) {
        if (node.operand.getText() === "Infinity") return float(-Infinity);
        // -0 is a real value in JavaScript, so negative literals go through floats.
        return ts.isNumericLiteral(node.operand) && Number(node.operand.text) !== 0 && value.t === "int" ? int(-value.v) : op("fneg", this.fit(value, "float", node));
      }
      throw no(node, "this operator is not supported");
    }
    if (ts.isBinaryExpression(node)) return this.binary(node, env, want);
    if (ts.isConditionalExpression(node)) {
      const goal = want ?? this.join(this.expr(node.whenTrue, this.sideEnv(node, env, true)).t, this.expr(node.whenFalse, this.sideEnv(node, env, false)).t, node);
      return this.branch(node.condition, env, (e) => this.expr(node.whenTrue, e, goal), (e) => this.expr(node.whenFalse, e, goal), false);
    }
    if (ts.isArrayLiteralExpression(node)) return this.array(node, env, want);
    if (ts.isObjectLiteralExpression(node)) return this.object(node, env, want);
    if (ts.isPropertyAccessExpression(node)) return this.property(node, env);
    if (ts.isElementAccessExpression(node)) {
      const owner = this.expr(node.expression, env);
      if (owner.t[0] === "tuple" && ts.isNumericLiteral(node.argumentExpression) && Number(node.argumentExpression.text) + 1 < owner.t.length) {
        const i = Number(node.argumentExpression.text);
        return { k: "proj", e: owner, i, t: owner.t[i + 1] };
      }
      if (isList(owner.t)) return op("jsget", owner, this.expr(node.argumentExpression, env, "int"));
      throw no(node, "this index is not supported");
    }
    if (ts.isNewExpression(node) && node.expression.getText() === "Map" && !node.arguments?.length) {
      const t = node.typeArguments ? ["dict", this.p.type(node.typeArguments[0], "key"), this.p.type(node.typeArguments[1], "value")] : want;
      if (!t || t[0] !== "dict") throw no(node, "give the Map its types");
      return { k: "list", es: [], t };
    }
    if (ts.isCallExpression(node)) return this.call(node, env, want);
    throw no(node, `${K[node.kind]} is not supported`);
  }

  sideEnv(node, env, side) {
    let seen = env;
    try {
      this.branch(node.condition, env, (e) => { if (side) seen = e; return bool(true); }, (e) => { if (!side) seen = e; return bool(true); }, false);
    } catch (error) {
      if (!(error instanceof Unsupported)) throw error;
    }
    return seen;
  }

  join(a, b, node) {
    if (same(a, b)) return a;
    if ((a === "int" && b === "float") || (a === "float" && b === "int")) return "float";
    if (same(a, ["opt", "?"])) return isOpt(b) ? b : ["opt", b];
    if (same(b, ["opt", "?"])) return isOpt(a) ? a : ["opt", a];
    if (isOpt(a) && same(a[1], b)) return a;
    if (isOpt(b) && same(b[1], a)) return b;
    throw no(node, `the two sides have different types: ${show(a)} and ${show(b)}`);
  }

  binary(node, env, want) {
    const kind = node.operatorToken.kind;
    if (kind === K.AmpersandAmpersandToken || kind === K.BarBarToken) {
      const value = this.testsOption(node, env) ? null : this.expr(node.left, env);
      if (value && value.t !== "bool") throw no(node, "&& and || are supported on conditions only; use ?? or ?:");
      return this.condition(node, env);
    }
    if (kind === K.QuestionQuestionToken) {
      const left = this.expr(node.left, env);
      if (!isOpt(left.t)) return left;
      const goal = want ?? this.join(left.t[1], this.expr(node.right, env).t, node);
      const name = this.fresh("got");
      return { k: "match", e: left, v: name, some: this.fit(variable(name, left.t[1]), goal, node), none: this.expr(node.right, env, goal), t: goal };
    }
    if (this.emptyTest(node)) return this.condition(node, env);
    const a = this.expr(node.left, env);
    const b = this.expr(node.right, env);
    const compare = {
      [K.LessThanToken]: ["lt", a, b], [K.LessThanEqualsToken]: ["le", a, b], [K.GreaterThanToken]: ["lt", b, a], [K.GreaterThanEqualsToken]: ["le", b, a],
      [K.EqualsEqualsEqualsToken]: ["eq", a, b], [K.ExclamationEqualsEqualsToken]: ["eq", a, b],
    }[kind];
    if (!compare) return this.arithmetic(kind, a, b, node);
    const [name, x, y] = compare;
    const result = this.compare(name, x, y, node);
    return kind === K.ExclamationEqualsEqualsToken ? op("not", result) : result;
  }

  compare(name, x, y, node) {
    if (name === "eq" && isOpt(x.t) !== isOpt(y.t)) {
      const [maybe, value] = isOpt(x.t) ? [x, y] : [y, x];
      const got = this.fresh("got");
      return { k: "match", e: maybe, v: got, some: this.compare("eq", variable(got, maybe.t[1]), value, node), none: bool(false), t: "bool" };
    }
    if (name === "eq" && x.t === "str" && y.t === "str") return op("seq", x, y);
    if (name === "eq" && x.t === "bool" && y.t === "bool") return op("beq", x, y);
    if (x.t === "int" && y.t === "int") return op(`i${name}`, x, y);
    if (["int", "float"].includes(x.t) && ["int", "float"].includes(y.t)) return op(`f${name}`, this.fit(x, "float", node), this.fit(y, "float", node));
    throw no(node, `can't compare ${show(x.t)} and ${show(y.t)}`);
  }

  array(node, env, want) {
    if (want?.[0] === "tuple") {
      if (want.length - 1 !== node.elements.length || node.elements.some(ts.isSpreadElement)) throw no(node, `expected ${show(want)}`);
      return { k: "tup", es: node.elements.map((e, i) => this.expr(e, env, want[i + 1])), t: want };
    }
    let item = isList(want) ? want[1] : undefined;
    if (!item) {
      if (!node.elements.length) throw no(node, "give an empty array a type, such as `const out: Position[] = []`");
      const first = node.elements[0];
      item = ts.isSpreadElement(first) ? this.list(first.expression, env).t[1] : this.expr(first, env).t;
      if (item === "int") item = "float";
    }
    const t = ["list", item];
    let result = null;
    let run = [];
    const flush = () => {
      if (run.length || !result) {
        const part = { k: "list", es: run, t };
        result = result ? op("append", result, part) : part;
      }
      run = [];
    };
    for (const e of node.elements) {
      if (ts.isSpreadElement(e)) {
        if (run.length) flush();
        const spread = this.fit(this.list(e.expression, env, t), t, e);
        result = result ? op("append", result, spread) : spread;
      } else run.push(this.expr(e, env, item));
    }
    if (run.length || !result) flush();
    return result;
  }

  object(node, env, want) {
    const goal = isOpt(want) ? want[1] : want;
    if (goal?.[0] !== "rec") throw no(node, "give this object a declared type");
    const fields = new Map(this.p.structs[goal[1]]);
    const fs = {};
    for (const m of node.properties) {
      const name = m.name?.getText();
      if (!fields.has(name)) throw no(m, `${goal[1]} has no such field`);
      if (ts.isPropertyAssignment(m)) fs[name] = this.expr(m.initializer, env, fields.get(name));
      else if (ts.isShorthandPropertyAssignment(m)) fs[name] = this.fit(variable(name, env.types.get(name) ?? this.unknown(m)), fields.get(name), m);
      else throw no(m, "only plain fields are supported");
    }
    for (const [name, t] of fields) {
      if (name in fs) continue;
      if (!this.p.undef.has(`${goal[1]}.${name}`)) throw no(node, `missing field ${name}`);
      fs[name] = none(t[1]);
    }
    return { k: "rec", r: goal[1], fs, t: goal };
  }

  unknown(node) {
    throw no(node, "unknown name");
  }

  property(node, env) {
    const name = node.name.text;
    if (ts.isIdentifier(node.expression) && !env.types.has(node.expression.text)) {
      const constant = this.p.constants.get(node.expression.text);
      const object = constant && this.plain(constant);
      if (object && ts.isObjectLiteralExpression(object)) {
        const field = object.properties.find((q) => ts.isPropertyAssignment(q) && q.name.getText() === name);
        if (field) return this.expr(field.initializer, { types: new Map(), narrow: new Map(), fixed: new Set() });
      }
      throw no(node, "unknown name");
    }
    const owner = this.expr(node.expression, env);
    if (isOpt(owner.t)) {
      if (!node.questionDotToken) throw no(node, "this may be null or undefined here; check it first");
      const got = this.fresh("got");
      const inner = this.field(variable(got, owner.t[1]), name, node);
      const t = isOpt(inner.t) ? inner.t : ["opt", inner.t];
      return { k: "match", e: owner, v: got, some: this.fit(inner, t, node), none: none(t[1]), t };
    }
    return this.field(owner, name, node);
  }

  field(owner, name, node) {
    if (name === "length" && isList(owner.t)) return op("len", owner);
    if (name === "size" && owner.t[0] === "dict") return op("dictlen", owner);
    if (owner.t[0] !== "rec") throw no(node, `${show(owner.t)} has no field ${name}`);
    const found = this.p.structs[owner.t[1]].find(([f]) => f === name);
    if (!found) throw no(node, `${owner.t[1]} has no field ${name}`);
    return { k: "field", e: owner, f: name, t: found[1] };
  }

  list(node, env, want) {
    const plain = this.plain(node);
    if (ts.isCallExpression(plain) && ts.isPropertyAccessExpression(plain.expression) && ["entries", "keys", "values"].includes(plain.expression.name.text) && !plain.arguments.length) {
      const owner = this.expr(plain.expression.expression, env);
      const name = plain.expression.name.text;
      if (owner.t[0] === "dict") return op({ entries: "dictitems", keys: "dictkeys", values: "dictvalues" }[name], owner);
      if (isList(owner.t) && name === "entries") return op("enum", owner);
    }
    const value = this.expr(plain, env, want);
    if (value.t[0] === "dict") return op("dictitems", value);
    if (!isList(value.t)) throw no(node, `can't loop over ${show(value.t)}`);
    return value;
  }

  // An inline arrow function applied to one element. Returns the bound name, its scope and a wrapper.
  arrow(node, element, env) {
    if (!ts.isArrowFunction(node) || node.parameters.length !== 1) throw no(node, "use an inline arrow function with one parameter");
    const target = node.parameters[0].name;
    let inside;
    let name;
    let made = [];
    if (ts.isIdentifier(target)) {
      name = target.text;
      if (env.types.has(name)) throw no(target, "this name is already used; pick another");
      inside = this.bind(env, name, element);
    } else {
      name = this.fresh("item");
      [made, inside] = this.assign(target, variable(name, element), this.bind(env, name, element), true);
    }
    let body = node.body;
    if (ts.isBlock(body)) {
      const statements = [...body.statements];
      const last = statements.pop();
      if (!last || !ts.isReturnStatement(last) || !last.expression || !statements.every(ts.isVariableStatement)) throw no(node, "an arrow function may hold const lines and one return; use a for loop for more");
      for (const s of statements) {
        const [lines, next] = this.statement(s, inside);
        made.push(...lines);
        inside = next;
      }
      body = last.expression;
    }
    const wrap = (e) => made.reduceRight((rest, s) => ({ k: "let", n: s.n, e: s.e, b: rest, t: rest.t }), e);
    return { name, inside, body, wrap, returns: node.type };
  }

  call(node, env, want) {
    const f = node.expression;
    if (ts.isIdentifier(f)) {
      if (!this.p.functions.has(f.text)) throw no(node, "this function is not known here");
      const target = this.visit(f.text);
      if (node.arguments.length > target.params.length) throw no(node, "too many arguments");
      const as = target.params.map(([, t], i) => {
        if (i < node.arguments.length) return this.expr(node.arguments[i], env, t);
        if (!target.undefParams[i]) throw no(node, "missing argument");
        return none(t[1]);
      });
      return { k: "call", n: f.text, as, t: target.ret };
    }
    if (!ts.isPropertyAccessExpression(f)) throw no(node, "this call is not supported");
    const method = f.name.text;
    if (ts.isIdentifier(f.expression) && f.expression.text === "Math" && !env.types.has("Math")) return this.math(node, method, env);
    const owner = this.expr(f.expression, env);
    if (owner.t[0] === "dict") {
      if (method === "get" && node.arguments.length === 1) return op("dictget?", owner, this.expr(node.arguments[0], env, owner.t[1]));
      if (method === "has" && node.arguments.length === 1) return op("dicthas", owner, this.expr(node.arguments[0], env, owner.t[1]));
    }
    if (isList(owner.t)) {
      if (["map", "filter", "flatMap", "some", "every", "find"].includes(method) && node.arguments.length === 1) {
        const a = this.arrow(node.arguments[0], owner.t[1], env);
        if (method === "map") {
          const body = a.wrap(this.expr(a.body, a.inside, isList(want) ? want[1] : a.returns ? this.p.type(a.returns, "result") : undefined));
          if (body.t === "int") return { k: "map", x: a.name, src: owner, body: this.fit(body, "float", node), t: ["list", "float"] };
          return { k: "map", x: a.name, src: owner, body, t: ["list", body.t] };
        }
        if (method === "flatMap") {
          const body = a.wrap(this.list(a.body, a.inside, want));
          return { k: "flat", x: a.name, src: owner, body, t: body.t };
        }
        const test = a.wrap(this.condition(a.body, a.inside));
        const kept = { k: "filter", x: a.name, src: owner, body: test, t: owner.t };
        if (method === "filter") return kept;
        if (method === "some") return op("not", op("ieq", op("len", kept), int(0)));
        if (method === "every") return op("ieq", op("len", kept), op("len", owner));
      }
      if (method === "slice" && !node.arguments.length) return owner;
      if (method === "concat" && node.arguments.length === 1) return op("append", owner, this.expr(node.arguments[0], env, owner.t));
      if (method === "join" && node.arguments.length === 1 && owner.t[1] === "str") return op("join", this.expr(node.arguments[0], env, "str"), owner);
    }
    throw no(node, "this call is not supported");
  }

  math(node, method, env) {
    if (["min", "max"].includes(method)) {
      let values = null;
      for (const a of node.arguments) {
        const part = ts.isSpreadElement(a) ? this.list(a.expression, env) : { k: "list", es: [this.expr(a, env, "float")], t: ["list", "float"] };
        values = values ? op("append", values, part) : part;
      }
      if (!values || !same(values.t, ["list", "float"])) throw no(node, "Math.min and Math.max need numbers");
      return { k: "jsfold", n: `Math.${method}`, e: values, t: "float" };
    }
    if (method === "abs") return op("fabs", this.expr(node.arguments[0], env, "float"));
    if (["sqrt", "cos", "sin", "tan", "atan2", "exp", "log", "hypot", "pow", "round", "floor", "ceil", "trunc", "sign"].includes(method) && !node.arguments.some(ts.isSpreadElement))
      return { k: "fn", n: `Math.${method}`, as: node.arguments.map((a) => this.expr(a, env, "float")), t: "float" };
    throw no(node, "this Math function is not supported");
  }

  // The shared form has values, not references. Only lists and Maps made in this function may change,
  // and a changed one may be stored elsewhere only after its last change, in the block that makes it.
  checkSharing(node, params) {
    const changed = new Set();
    const look = (n) => {
      if (ts.isBinaryExpression(n) && n.operatorToken.kind >= K.FirstAssignment && n.operatorToken.kind <= K.LastAssignment && !ts.isIdentifier(n.left)) throw no(n, "changing part of a value in place is not supported; build a new one");
      if (ts.isDeleteExpression(n)) throw no(n, "delete is not supported");
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ["push", "set"].includes(n.expression.name.text)) {
        if (!ts.isIdentifier(n.expression.expression)) throw no(n, "push and set work on a local variable only");
        changed.add(n.expression.expression.text);
      }
      ts.forEachChild(n, look);
    };
    look(node.body);
    const problem = [...changed].find((name) => params.includes(name));
    if (problem) throw no(node.name, `parameter ${problem} is changed in place; build a new value`);
    const scan = (block) => {
      const statements = block.statements ?? [];
      for (const name of changed) {
        const at = statements.findIndex((s) => ts.isVariableStatement(s) && s.declarationList.declarations.some((d) => d.name.getText() === name));
        if (at < 0) continue;
        const d = statements[at].declarationList.declarations.find((x) => x.name.getText() === name);
        const init = this.plain(d.initializer);
        if (!(ts.isArrayLiteralExpression(init) || ts.isNewExpression(init) || (ts.isCallExpression(init) && ts.isPropertyAccessExpression(init.expression) && ["map", "filter", "flatMap", "slice", "concat"].includes(init.expression.name.text)))) throw no(d, `${name} is changed in place, so it must start as a new array or Map`);
        const rest = statements.slice(at + 1);
        const last = rest.findLastIndex((s) => this.changes(s).has(name));
        rest.forEach((s, i) => {
          if (i <= last && this.sharesName(s, name)) throw no(s, `${name} is stored while it is still being changed`);
        });
        if (last >= 0 && rest.slice(0, last + 1).some((s) => ts.isForOfStatement(s) && this.root(s.expression) === name)) throw no(d, `${name} is changed while a loop reads it`);
        changed.delete(name);
      }
      const deeper = (n) => (ts.isBlock(n) ? scan(n) : ts.forEachChild(n, deeper));
      statements.forEach((s) => ts.forEachChild(s, deeper));
    };
    scan(node.body);
    if (changed.size) throw no(node.name, `${[...changed][0]} is changed in place but not created in a plain const line`);
  }

  // Whether a statement gives a bare variable a second home.
  sharesName(node, name) {
    let found = false;
    const look = (n) => {
      if (ts.isIdentifier(n) && n.text === name) {
        const parent = n.parent;
        const read = (ts.isPropertyAccessExpression(parent) && parent.expression === n) || (ts.isElementAccessExpression(parent) && parent.expression === n) || ts.isSpreadElement(parent) || (ts.isForOfStatement(parent) && parent.expression === n) || (ts.isBinaryExpression(parent) && parent.left === n);
        if (!read) found = true;
      }
      ts.forEachChild(n, look);
    };
    look(node);
    return found;
  }
}

// Puts a rewrite into a file: the target is replaced where it stands and new helpers go before it.
function splice(file, target, rewrite, taken) {
  const parse = (name, text) => {
    const parsed = ts.createSourceFile(name, text, ts.ScriptTarget.Latest, true);
    if (parsed.parseDiagnostics.length) throw new Unsupported(`syntax error in the rewrite: ${ts.flattenDiagnosticMessageText(parsed.parseDiagnostics[0].messageText, " ")}`);
    return parsed;
  };
  const added = parse("rewrite.ts", rewrite);
  for (const s of added.statements) {
    if (!ts.isFunctionDeclaration(s) && !ts.isTypeAliasDeclaration(s)) throw no(s, "a rewrite may only contain functions and type aliases");
    if (s.name.text !== target && taken.includes(s.name.text)) throw no(s, `${s.name.text} already exists; pick another name for a helper`);
  }
  const now = added.statements.filter((s) => ts.isFunctionDeclaration(s) && s.name.text === target);
  if (now.length !== 1) throw new Unsupported(`the rewrite must define ${target} exactly once`);
  const before = parse(file.name, file.text).statements.find((s) => ts.isFunctionDeclaration(s) && s.name.text === target);
  const head = (f) => [f.parameters.map((x) => x.getText()).join(","), f.type?.getText() ?? "", (f.modifiers ?? []).map((m) => m.getText()).join(" ")].join("|").replace(/\s+/g, "");
  if (head(before) !== head(now[0])) throw no(now[0].name, "keep the first line of the function exactly as it was: export, parameters and types");
  return file.text.slice(0, before.getStart()) + rewrite.trim() + file.text.slice(before.getEnd());
}

function functionText(file, target) {
  const parsed = ts.createSourceFile(file.name, file.text, ts.ScriptTarget.Latest, true);
  return parsed.statements.find((s) => ts.isFunctionDeclaration(s) && s.name.text === target).getText();
}

const request = JSON.parse(readFileSync(0, "utf8"));
let answer;
try {
  if (request.rewrite !== undefined) {
    const taken = new Program(request.sources, []);
    answer = { ok: splice(request.file, request.target, request.rewrite, [...taken.functions.keys(), ...taken.aliases.keys(), ...taken.constants.keys()]) };
  } else if (request.file) answer = { ok: functionText(request.file, request.target) };
  else answer = { ok: new Program(request.sources, request.externs).translate(request.target) };
} catch (error) {
  if (!(error instanceof Unsupported)) throw error;
  answer = { unsupported: error.message };
}
// Float bits need more digits than a JavaScript number has, so they are written as raw integers.
process.stdout.write(JSON.stringify(answer).replace(/\{"\$bits":"(\d+)"\}/g, "$1"));
