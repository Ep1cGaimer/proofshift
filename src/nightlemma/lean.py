"""The shared form to Lean: definitions for the old and the new version, and the fixed statement.

Plain code writes everything in this file's output. The model never edits it; its proof goes in a
separate file that imports it.
"""

from __future__ import annotations

import json
from typing import Any

from .ir import (
    MACHINE,
    OPS,
    Expr,
    Stmt,
    Type,
    Unsupported,
    is_partial,
    partial_functions,
    walk,
    walk_body,
)

# Every word Lean 4.37.1 treats as a token, read from its own parser, plus names the generator uses.
KEYWORDS = set(
    (
        "E F Prop Sort StateRefT Type abbrev add_decl_doc assert_not_exists assert_not_imported at attribute aux_def "
        "axiom bif binder_predicate break builtin_cbv_simproc builtin_cbv_simproc_decl builtin_dsimproc "
        "builtin_dsimproc_decl builtin_grind_propagator builtin_initialize builtin_simproc builtin_simproc_decl by "
        "by_elab calc catch cbv_eval cbv_simproc cbv_simproc_decl class coinductive coinductive_fixpoint continue "
        "dbg_trace declare_bitwise_int_theorems declare_bitwise_uint_theorems declare_command_config_elab "
        "declare_command_config_elab_legacy declare_config_elab declare_config_elab_legacy declare_core_config_elab "
        "declare_decidable_int_quantifiers declare_decidable_uint_quantifiers declare_eval_bin "
        "declare_eval_bin_bitwise declare_eval_bin_bool_pred declare_int_theorems declare_simp_like_tactic "
        "declare_sint_simprocs declare_syntax_cat declare_term_config_elab declare_uint_simprocs "
        "declare_uint_theorems decreasing_by def def_eval_config_item deprecated_module deprecated_syntax deriving do "
        "docs_to_verso dsimproc dsimproc_decl elab elab_rules elab_stx_quot else end eval_prec eval_prio example "
        "exists export extends false finally for forall from fun generalizing grind_annotated grind_pattern "
        "grind_propagator have haveI hiding idbg if import in include include_str inductive inductive_fixpoint "
        "inferInstanceAs infix infixl infixr init_grind_norm init_quot initialize instance leading_parser let letI "
        "let_delayed let_expr let_fun let_tmp local logNamedError logNamedErrorAt logNamedWarning logNamedWarningAt "
        "macro macro_rules match match_expr matches max_prec meta mod_cast monotonicity_by mut mutual namespace "
        "nat_lit no_index nofun nomatch noncomputable none nonrec norm_cast_add_elim notation omit opaque open "
        "partial partial_fixpoint postfix prefix private protected public pure recall recommended_spelling "
        "register_builtin_option register_error_explanation register_grind_attr register_label_attr "
        "register_linter_set register_option register_parser_alias register_simp_attr register_sym_dsimp "
        "register_sym_simp register_sym_simp_attr register_tactic_tag renaming repeat reprove return run_cmd run_elab "
        "run_meta scoped seal section set_library_suggestions set_option show show_panel_widgets show_term "
        "show_term_elab simproc simproc_decl some sorry structure suffices syntax tactic_alt tactic_extension "
        "tactic_name tactic_tag termination_by test_extern then theorem throwError throwErrorAt throwNamedError "
        "throwNamedErrorAt trailing_parser true try unif_hint universe unless unlock_limits unsafe unseal until using "
        "variable where while with with_annotate_term with_weak_namespace without_expected_type "
    ).split()
)

SIMPLE_OPS = {
    "iadd": "({0} + {1})", "isub": "({0} - {1})", "imul": "({0} * {1})", "ineg": "(-{0})", "iabs": "(Int.natAbs {0} : Int)",
    "imax": "(max {0} {1})", "imin": "(min {0} {1})", "ifloordiv": "NL.pyFloorDiv {0} {1}", "imod": "NL.pyMod {0} {1}",
    "itruediv": "NL.pyIntDiv {0} {1}", "ofint": "(NL.Flt.ofInt {0} : F)",
    "fadd": "(NL.Flt.add {0} {1})", "fsub": "(NL.Flt.sub {0} {1})", "fmul": "(NL.Flt.mul {0} {1})", "fdiv": "(NL.Flt.div {0} {1})",
    "pydiv": "NL.pyDiv {0} {1}", "fneg": "(NL.Flt.neg {0})", "fabs": "(NL.Flt.abs {0})",
    "pyfmax": "(NL.pyMaxF {0} {1})", "pyfmin": "(NL.pyMinF {0} {1})",
    "feq": "(NL.Flt.eq {0} {1})", "flt": "(NL.Flt.lt {0} {1})", "fle": "(NL.Flt.le {0} {1})",
    "fround": "(NL.Flt.round {0} {1})", "fsum": "(NL.Flt.sum {0})", "fsorted": "(NL.Flt.sorted {0})",
    "isum": "(NL.sumInt {0})", "maxints": "NL.pyMaxInts {0}", "minints": "NL.pyMinInts {0}",
    "beq": "({0} == {1})", "concat": "({0} ++ {1})", "intstr": "(toString {0})", "join": "(String.intercalate {0} {1})",
    "sortedstr": "(NL.sortedStr {0})", "len": "(NL.len {0})", "append": "({0} ++ {1})", "reverse": "(List.reverse {0})",
    "pyget": "NL.pyGet {0} {1}", "jsget": "NL.jsGet {0} {1}", "slice": "(NL.pySlice {0} {1} {2})",
    "range": "(NL.pyRange {0} {1})", "rangestep": "NL.pyRangeStep {0} {1} {2}", "enum": "(NL.pyEnum {0})", "zip": "(List.zip {0} {1})",
    "dictget?": "(NL.dictGet? {0} {1})", "dictget": "NL.dictGet {0} {1}", "dicthas": "(NL.dictHas {0} {1})",
    "dictset": "(NL.dictSet {0} {1} {2})", "dictsetdefault": "(NL.dictSetDefault {0} {1} {2})",
    "dictitems": "{0}", "dictkeys": "(List.map Prod.fst {0})", "dictvalues": "(List.map Prod.snd {0})", "dictlen": "(NL.len {0})",
    "madd": "({0} + {1})", "msub": "({0} - {1})", "mmul": "({0} * {1})", "mneg": "(-{0})",
    "mand": "({0} &&& {1})", "mor": "({0} ||| {1})", "mxor": "({0} ^^^ {1})", "mnot": "(~~~{0})", "mmax": "(max {0} {1})", "mmin": "(min {0} {1})",
    "mshl": "({0} <<< {1})", "mshr": "({0} >>> {1})", "mushr": "(NL.jUShr {bits} {0} {1})",
    "cadd": "NL.cAdd {0} {1}", "csub": "NL.cSub {0} {1}", "cmul": "NL.cMul {0} {1}", "cneg": "NL.cNeg {0}",
    "cdiv": "NL.cDiv {0} {1}", "crem": "NL.cRem {0} {1}", "cshl": "NL.cShl {bits} {0} {1}", "cshr": "NL.cShr {bits} {0} {1}",
    "jdiv": "NL.jDiv {0} {1}", "jrem": "NL.jRem {0} {1}", "mrange": "(NL.mRange {0} {1})", "mrangedown": "(NL.mRangeDown {0} {1})",
    "msorted": "(NL.mSorted {0})", "csortf": "NL.cSortF {0}", "filled": "NL.filled {0} {1}",
    "repeat": "(List.replicate (Int.toNat {1}) {0})", "repeats": "(NL.pyRepeat {0} {1})", "sortedints": "(NL.sortedInts {0})",
    "ipowv": "NL.pyPow {0} {1}", "ishlv": "NL.pyShl {0} {1}", "ishrv": "NL.pyShr {0} {1}", "popfirst": "NL.pyPopFirst {0}", "insert": "(NL.pyInsert {0} {1} {2})",
    "toseq": "{0}", "unseq": "{0}", "poplast": "NL.pyPop {0}", "strlen": "((String.length {0} : Nat) : Int)",
    "ipow": "({0} ^ (Int.toNat {1}))", "ishr": "(Int.fdiv {0} (2 ^ (Int.toNat {1})))", "imodlit": "(Int.fmod {0} {1})",
    "iand": "(NL.pyAnd {0} {1})", "ior": "(NL.pyOr {0} {1})", "ixor": "(NL.pyXor {0} {1})", "tobyte": "NL.toByte {0}", "translate": "NL.pyTranslate {0} {1}",
    "slicestep": "(NL.pySliceStep {0} {1} {2} {3})", "sliceset": "(NL.pySliceSet {0} {1} {2} {3})",
    "setstep": "NL.pySetStep {0} {1} {2} {3} {4}", "setstepbytes": "NL.pySetStepBytes {0} {1} {2} {3} {4}", "setanystepbytes": "NL.pySetAnyStepBytes {0} {1} {2} {3} {4}",
}  # fmt: skip
PROPS = {"geq": "{0} = {1}", "listhas": "{1} ∈ {0}", "meq": "{0} = {1}", "mlt": "{0} < {1}", "mle": "{0} ≤ {1}", "ieq": "{0} = {1}", "ilt": "{0} < {1}", "ile": "{0} ≤ {1}", "seq": "{0} = {1}"}


def error_term(kind: str) -> str:
    """A kind of failure in Lean, such as `.index` or `(.other "NotInvertible")`."""
    return f"(.other {json.dumps(kind[6:])})" if kind.startswith("other:") else f".{kind}"


def ident(name: str) -> str:
    name = name.replace(".", "_").replace("$", "_")
    return f"{name}_" if name in KEYWORDS else name


def lean_type(t: Type) -> str:
    if isinstance(t, str):
        return {"ZZ": "Unit", "int": "Int", "float": "F", "bool": "Bool", "str": "String", "i32": "Int32", "i64": "Int64", "u32": "UInt32", "u64": "UInt64", "u8": "UInt8"}[t]
    if t[0] == "rec":
        return f"({ident(t[1])} F)"
    if t[0] == "tuple":
        return "(" + " × ".join(lean_type(x) for x in t[1:]) + ")"
    if t[0] == "dict":
        return f"(NL.Dict {lean_type(t[1])} {lean_type(t[2])})"
    return f"({'Option' if t[0] == 'opt' else 'List'} {lean_type(t[1])})"


def tuple_part(base: str, index: int, size: int) -> str:
    if size == 1:
        return base
    return base + ".2" * index + (".1" if index < size - 1 else "")


def assigned(body: list[Stmt]) -> list[str]:
    """Variables a block can change, in order of first change, loops and branches included."""
    names: list[str] = []
    for s in body:
        found: list[str] = []
        if s["s"] == "let":
            found = [s["n"]]
        elif s["s"] in ("if", "match"):
            found = assigned(s["a"]) + assigned(s["b"])
        elif s["s"] == "for":
            found = [n for n in assigned(s["body"]) if n != s["x"]]
        elif s["s"] == "while":
            found = assigned(s["body"])
        names += [n for n in dict.fromkeys(found) if n not in names]
    return names


def leaves(body: list[Stmt], kinds: tuple[str, ...]) -> bool:
    """Whether a block can end early in one of these ways."""
    for s in body:
        if s["s"] in kinds:
            return True
        if s["s"] in ("if", "match") and (leaves(s["a"], kinds) or leaves(s["b"], kinds)):
            return True
        if s["s"] in ("for", "while") and "ret" in kinds and leaves(s["body"], ("ret",)):
            return True
    return False


class FunctionEmitter:
    def __init__(self, module: dict[str, Any], failing: set[str], names: dict[str, str]) -> None:
        self.module = module
        self.failing = failing
        self.names = names
        self.count = 0
        self.size = 0
        self.later: list[set[str]] = [set()]  # names that the code after the enclosing blocks still reads

    def fresh(self, hint: str) -> str:
        self.count += 1
        return f"{hint}'{self.count}"

    def partial(self, node: Any) -> bool:
        return any(is_partial(n, self.module, self.failing) for n in walk(node))

    def partial_body(self, body: list[Stmt]) -> bool:
        return any(is_partial(n, self.module, self.failing) for n in walk_body(body)) or any(
            n.get("s") == "while" or (n.get("s") == "for" and leaves(n["body"], ("break", "ret"))) for n in walk_body(body)
        )

    def function(self, fn: dict[str, Any]) -> str:
        partial = fn["name"] in self.failing
        scope = [n for n, _ in fn["params"]]

        def done(term: str) -> str:
            return f"pure {term}" if partial else term

        self.inside = fn["name"]
        lines = self.block(fn["body"], scope, partial, {"ret": done}, None)
        if any(n.get("k") == "call" and n["n"] == fn["name"] for n in walk_body(fn["body"])):
            # It calls itself: `self'` stands for the function, and its arguments travel as one tuple.
            size = len(fn["params"])
            kinds = " × ".join(lean_type(t) for _, t in fn["params"]) or "Unit"
            opened = [f"let {ident(n)} : {lean_type(t)} := {tuple_part("args'", i, size)}" for i, (n, t) in enumerate(fn["params"])]
            given = "(" + ", ".join(ident(n) for n, _ in fn["params"]) + ")"
            inner = "\n".join("    " + x for part in [*opened, *lines] for x in part.split("\n"))
            lines = [f"NL.recur (fun self' (args' : {kinds}) => do\n{inner}) {given}"]
            partial_head = ""
        else:
            partial_head = " do" if partial else ""
        params = " ".join(f"({ident(n)} : {lean_type(t)})" for n, t in fn["params"])
        result = f"NL.Res {lean_type(fn['ret'])}" if partial else lean_type(fn["ret"])
        head = f"def {ident(fn['name'])} (E : Ext F) {params} : {result} :="
        return "\n".join([head + partial_head, *("  " + line for line in lines)])

    # Statements

    def block(self, body: list[Stmt], scope: list[str], partial: bool, exits: dict[str, Any], fall: Any) -> list[str]:
        self.size += len(body)
        if self.size > 4000:
            raise Unsupported("too many branches with early exits; simplify the control flow")
        lines: list[str] = []
        for index, s in enumerate(body):
            rest = body[index + 1 :]
            kind = s["s"]
            if kind == "let":
                term = self.term(s["e"], lines)
                lines.append(f"let {ident(s['n'])} : {lean_type(s['e']['t'])} := {term}")
                scope = [*scope, s["n"]] if s["n"] not in scope else scope
            elif kind == "ret":
                lines.append(exits["ret"](self.term(s["e"], lines)))
                return lines
            elif kind == "cont":
                lines.append(exits["cont"]())
                return lines
            elif kind == "break":
                lines.append(exits["break"]())
                return lines
            elif kind in ("if", "match"):
                early = ("ret", "cont", "break")
                if leaves(s["a"], early) or leaves(s["b"], early):
                    outer = self.later[-1]

                    def after(sc: list[str], rest: list[Stmt] = rest, outer: set[str] = outer) -> list[str]:
                        self.later.append(outer)
                        made = self.block(rest, sc, partial, exits, fall)
                        self.later.pop()
                        return made

                    self.later.append(outer | {n["n"] for r in rest for n in walk(r) if n.get("k") == "var"})
                    lines += self.fork(s, scope, lines, partial, exits, after)
                    self.later.pop()
                    return lines
                changed = [n for n in dict.fromkeys(assigned(s["a"]) + assigned(s["b"])) if n in scope or (n in assigned(s["a"]) and n in assigned(s["b"]))]
                used = {n["n"] for r in rest for n in walk(r) if n.get("k") == "var"} | self.later[-1]
                changed = [n for n in changed if n in scope or n in used]
                inner = self.partial_body(s["a"]) or self.partial_body(s["b"])
                state = "(" + ", ".join(ident(n) for n in changed) + ")" if changed else "()"

                def close(sc: list[str], state: str = state, inner: bool = inner) -> list[str]:
                    return [f"pure {state}" if inner else state]

                self.later.append(used)
                made = self.fork(s, scope, lines, inner, {}, close)
                self.later.pop()
                name = self.fresh("st")
                text = "(" + "\n".join(made) + ")"
                lines.append(f"let {name} {'←' if inner else ':='} {text}".replace("\n", "\n  "))
                for i, n in enumerate(changed):
                    lines.append(f"let {ident(n)} := {tuple_part(name, i, len(changed))}")
                    scope = [*scope, n] if n not in scope else scope
            elif kind in ("for", "while"):
                done = self.loop(s, scope, lines, exits, rest, partial, fall)
                if done:
                    return lines
        lines += fall(scope)
        return lines

    def fork(self, s: Stmt, scope: list[str], lines: list[str], partial: bool, exits: dict[str, Any], after: Any) -> list[str]:
        do = " do" if partial else ""

        def side(body: list[Stmt], sc: list[str]) -> list[str]:
            return ["  " + x for part in self.block(body, sc, partial, exits, after) for x in part.split("\n")]

        if s["s"] == "if":
            test = self.prop(s["c"], lines)
            return [f"if {test} then{do}", *side(s["a"], scope), f"else{do}", *side(s["b"], scope)]
        subject = self.term(s["e"], lines)
        return [
            f"match {subject} with",
            f"| some {ident(s['v'])} =>{do}",
            *side(s["a"], [*scope, s["v"]]),
            f"| none =>{do}",
            *side(s["b"], scope),
        ]

    def loop(self, s: Stmt, scope: list[str], lines: list[str], exits: dict[str, Any], rest: list[Stmt], partial: bool, fall: Any) -> bool:
        endless = s["s"] == "while"
        source = "" if endless else self.term(s["src"], lines)
        state = [n for n in assigned(s["body"]) if n in scope]
        size = len(state)
        tup = "(" + ", ".join(ident(n) for n in state) + ")" if state else "()"
        st, out = self.fresh("st"), self.fresh("st")
        opened = [f"let {ident(n)} := {tuple_part(st, i, size)}" for i, n in enumerate(state)]
        # A loop variable with the name of an earlier variable that the loop also changes: the item must win over the carried value.
        item = "" if endless else ident(s["x"])
        if not endless and s["x"] in state:
            item = self.fresh("item")
            opened.append(f"let {ident(s['x'])} := {item}")
        early = endless or leaves(s["body"], ("break", "ret"))
        inner_partial = self.partial_body(s["body"]) or early
        inner_scope = scope if endless else [*scope, s["x"]]
        if early:
            kinds = {
                "ret": lambda t: f"pure (.ret {t})",
                "cont": lambda: f"pure (.next {tup})",
                "break": lambda: f"pure (.stop {tup})",
            }
        else:
            end = f"pure {tup}" if inner_partial else tup
            kinds = {"cont": lambda: end}
        self.later.append(set())
        body = opened + self.block(s["body"], inner_scope, inner_partial, kinds, lambda sc: [kinds["cont"]()])
        self.later.pop()
        do = " do" if inner_partial else ""
        text = "\n".join("    " + x for part in body for x in part.split("\n"))
        function = f"(fun {st}{'' if endless else ' ' + item} =>{do}\n{text})"
        if not early:
            name, arrow = ("List.foldlM (m := NL.Res)", "←") if inner_partial else ("List.foldl", ":=")
            lines.append(f"let {out} {arrow} {name} {function} {tup} {source}")
            lines += [f"let {ident(n)} := {tuple_part(out, i, size)}" for i, n in enumerate(state)]
            return False
        returns = leaves(s["body"], ("ret",))
        ret_type = "_" if returns else "Empty"
        lines.append(f"let {out} ← NL.{'whileStep' if endless else 'loopStep'} (ρ := {ret_type}) {function} {tup} {source}".rstrip())
        opened = [f"let {ident(n)} := {tuple_part(out, i, size)}" for i, n in enumerate(state)]
        after = opened + self.block(rest, scope, partial, exits, fall)
        lines += [f"match {out} with", f"| .inl {out} =>{' do' if partial else ''}", *("  " + x for part in after for x in part.split("\n"))]
        lines.append(f"| .inr r => {exits['ret']('r')}" if returns else "| .inr r => nomatch r")
        return True

    # Expressions. A part that can fail is bound first, in evaluation order, as `let u ← ...`.

    def term(self, e: Expr, binds: list[str]) -> str:
        return getattr(self, f"k_{e['k']}")(e, binds)

    def bind(self, action: str, binds: list[str]) -> str:
        name = self.fresh("u")
        binds.append(f"let {name} ← {action}")
        return name

    def scoped(self, e: Expr) -> tuple[bool, str]:
        """An expression inside its own scope, as (can fail, text)."""
        inner: list[str] = []
        term = self.term(e, inner)
        if not inner:
            return False, term
        return True, "(do\n" + "\n".join("  " + x for part in [*inner, f"pure {term}"] for x in part.split("\n")) + ")"

    def prop(self, e: Expr, binds: list[str]) -> str:
        if e["k"] == "op":
            name = e["op"]
            if name in PROPS:
                return PROPS[name].format(*(self.term(a, binds) for a in e["as"]))
            if name == "not":
                return f"¬({self.prop(e['as'][0], binds)})"
            if name in ("and", "or") and not self.partial(e["as"][1]):
                joiner = "∧" if name == "and" else "∨"
                return f"({self.prop(e['as'][0], binds)}) {joiner} ({self.prop(e['as'][1], binds)})"
        return f"{self.term(e, binds)} = true"

    def k_lit(self, e: Expr, binds: list[str]) -> str:
        v = e["v"]
        if e["t"] == "float":
            return f"(NL.Flt.lit {v} : F)"
        if e["t"] == "ZZ":
            return "()"
        if e["t"] == "bool":
            return "true" if v else "false"
        if e["t"] == "str":
            return lean_string(v)
        return f"({v} : {lean_type(e['t'])})"

    def k_none(self, e: Expr, binds: list[str]) -> str:
        return f"(none : {lean_type(e['t'])})"

    def k_some(self, e: Expr, binds: list[str]) -> str:
        return f"(some {self.term(e['e'], binds)})"

    def k_var(self, e: Expr, binds: list[str]) -> str:
        return ident(e["n"])

    def k_field(self, e: Expr, binds: list[str]) -> str:
        return f"{self.term(e['e'], binds)}.{ident(e['f'])}"

    def k_rec(self, e: Expr, binds: list[str]) -> str:
        values = ", ".join(f"{ident(f)} := {self.term(v, binds)}" for f, v in e["fs"].items())
        return f"({{ {values} }} : {ident(e['r'])} F)"

    def k_upd(self, e: Expr, binds: list[str]) -> str:
        base = self.term(e["e"], binds)
        return f"{{ {base} with {ident(e['f'])} := {self.term(e['v'], binds)} }}"

    def k_tup(self, e: Expr, binds: list[str]) -> str:
        return "(" + ", ".join(self.term(x, binds) for x in e["es"]) + ")"

    def k_proj(self, e: Expr, binds: list[str]) -> str:
        return tuple_part(self.term(e["e"], binds), e["i"], len(e["e"]["t"]) - 1)

    def k_list(self, e: Expr, binds: list[str]) -> str:
        return f"([{', '.join(self.term(x, binds) for x in e['es'])}] : {lean_type(e['t'])})"

    def k_op(self, e: Expr, binds: list[str]) -> str:
        name = e["op"]
        if name in ("and", "or"):
            a, b = e["as"]
            if self.partial(b):
                yes, no = (b, {"k": "lit", "t": "bool", "v": False}) if name == "and" else ({"k": "lit", "t": "bool", "v": True}, b)
                return self.k_if({"k": "if", "c": a, "a": yes, "b": no, "t": "bool"}, binds)
            return f"(decide ({self.prop(e, binds)}))"
        if name == "not" or name in PROPS:
            return f"(decide ({self.prop(e, binds)}))"
        bits = MACHINE.get(e["t"], (0,))[0] if isinstance(e["t"], str) else 0
        text = SIMPLE_OPS[name].format(*(self.term(a, binds) for a in e["as"]), bits=bits)
        return self.bind(text, binds) if OPS[name][2] else text

    def k_conv(self, e: Expr, binds: list[str]) -> str:
        value = self.term(e["e"], binds)
        if e["e"]["t"] == "u8":
            return f"(NL.byteInt {value})"
        if e["t"] == "int":
            return f"(NL.Machine.toInt {value})"
        return f"({'NL.Machine.ofInt' if e['e']['t'] == 'int' else 'NL.conv'} {value} : {lean_type(e['t'])})"

    def k_fail(self, e: Expr, binds: list[str]) -> str:
        return self.bind(f"(.error {error_term(e['kind'])} : NL.Res {lean_type(e['t'])})", binds)

    def k_idx(self, e: Expr, binds: list[str]) -> str:
        return self.bind(f"NL.idx .{e['kind']} {self.term(e['e'], binds)} {self.term(e['i'], binds)}", binds)

    def k_idxmodify(self, e: Expr, binds: list[str]) -> str:
        return self.change(f"NL.idxModify .{e['kind']}", e, binds)

    def k_ext(self, e: Expr, binds: list[str]) -> str:
        text = f"E.{ident(e['n'])} " + " ".join(self.term(a, binds) for a in e["as"])
        if not self.module["externs"][e["n"]]["raises"]:
            return f"({text})"
        return self.bind(f"NL.thrown ({text})" if self.module["lang"] == "typescript" else text, binds)

    def named(self, e: Expr, binds: list[str], method: str) -> str:
        args = ", ".join(self.term(a, binds) for a in e["as"])
        return f'NL.Flt.{method} {json.dumps(e["n"])} [{args}]'

    def k_fn(self, e: Expr, binds: list[str]) -> str:
        return f"({self.named(e, binds, 'fn')})"

    def k_jsfold(self, e: Expr, binds: list[str]) -> str:
        return f"(NL.{'jsMin' if e['n'] == 'Math.min' else 'jsMax'} {self.term(e['e'], binds)})"

    def k_fnr(self, e: Expr, binds: list[str]) -> str:
        return self.bind(self.named(e, binds, "fnR"), binds)

    def k_toint(self, e: Expr, binds: list[str]) -> str:
        return self.bind(self.named(e, binds, "toInt"), binds)

    def k_fmt(self, e: Expr, binds: list[str]) -> str:
        return f"(NL.Flt.fmt {json.dumps(e['n'])} {self.term(e['as'][0], binds)})"

    def k_call(self, e: Expr, binds: list[str]) -> str:
        if e["n"] == self.inside:
            return self.bind("self' (" + ", ".join(self.term(a, binds) for a in e["as"]) + ")", binds)
        text = f"{self.names[e['n']]} E " + " ".join(self.term(a, binds) for a in e["as"])
        return self.bind(text, binds) if e["n"] in self.failing else f"({text})"

    def choice(self, head: str, arms: list[tuple[str, Expr]], binds: list[str], t: Type) -> str:
        sides = [(label, *self.scoped(e)) for label, e in arms]
        if any(partial for _, partial, _ in sides):
            # The arms of a match must start in one column, and an arm that can fail takes several lines.
            between = "\n  " if head.startswith("match") else " "
            body = between.lstrip(" ") + between.join(f"{label} {text if partial else f'pure {text}'}" for label, partial, text in sides)
            return self.bind(f"({head} {body} : NL.Res {lean_type(t)})", binds)
        return f"({head} {' '.join(f'{label} {text}' for label, _, text in sides)})"

    def k_if(self, e: Expr, binds: list[str]) -> str:
        return self.choice(f"if {self.prop(e['c'], binds)}", [("then", e["a"]), ("else", e["b"])], binds, e["t"])

    def k_match(self, e: Expr, binds: list[str]) -> str:
        if e["some"].get("k") == "var" and e["some"]["n"] == e["v"]:
            partial, fallback = self.scoped(e["none"])
            if not partial:
                return f"(({self.term(e['e'], binds)}).getD {fallback})"
            if e["none"]["k"] == "fail":
                return self.bind(f"NL.need .{e['none']['kind']} {self.term(e['e'], binds)}", binds)
        head = f"match {self.term(e['e'], binds)} with"
        return self.choice(head, [(f"| some {ident(e['v'])} =>", e["some"]), ("| none =>", e["none"])], binds, e["t"])

    def k_let(self, e: Expr, binds: list[str]) -> str:
        value = self.term(e["e"], binds)
        partial, body = self.scoped(e["b"])
        text = f"(let {ident(e['n'])} := {value}; {body})"
        return self.bind(text, binds) if partial else text

    def each(self, e: Expr, binds: list[str], pure: str, failing: str) -> str:
        source = self.term(e["src"], binds)
        partial, body = self.scoped(e["body"])
        function = f"(fun {ident(e['x'])} => {body})"
        if partial:
            return self.bind(failing.format(f=function, xs=source), binds)
        return pure.format(f=function, xs=source)

    def k_map(self, e: Expr, binds: list[str]) -> str:
        if e["src"]["k"] == "filter" and self.partial(e["src"]["body"]) and self.partial(e["body"]):
            raise Unsupported("in one comprehension, only the filter or the element may fail; use a for loop")
        return self.each(e, binds, "(List.map {f} {xs})", "List.mapM (m := NL.Res) {f} {xs}")

    def k_filter(self, e: Expr, binds: list[str]) -> str:
        return self.each(e, binds, "(List.filter {f} {xs})", "NL.filterR {f} {xs}")

    def k_any(self, e: Expr, binds: list[str]) -> str:
        return self.each(e, binds, "(List.any {xs} {f})", "NL.anyR {f} {xs}")

    def k_all(self, e: Expr, binds: list[str]) -> str:
        return self.each(e, binds, "(List.all {xs} {f})", "NL.allR {f} {xs}")

    def k_flat(self, e: Expr, binds: list[str]) -> str:
        return self.each(e, binds, "(List.flatMap {f} {xs})", "List.flatten <$> List.mapM (m := NL.Res) {f} {xs}")

    def k_todict(self, e: Expr, binds: list[str]) -> str:
        return f"(NL.dictOf {self.term(e['e'], binds)})"

    def k_modify(self, e: Expr, binds: list[str]) -> str:
        return self.change("NL.pyModify", e, binds)

    def k_dictmodify(self, e: Expr, binds: list[str]) -> str:
        return self.change("NL.dictModify", e, binds)

    def change(self, function: str, e: Expr, binds: list[str]) -> str:
        base, index = self.term(e["e"], binds), self.term(e["i"], binds)
        partial, body = self.scoped(e["body"])
        inner = body if partial else f"pure {body}"
        return self.bind(f"{function} {base} {index} (fun {ident(e['x'])} => {inner})", binds)


def lean_string(value: str) -> str:
    out = []
    for c in value:
        if c in '"\\':
            out.append("\\" + c)
        elif c == "\n":
            out.append("\\n")
        elif ord(c) < 32 or ord(c) == 127:
            out.append(f"\\x{ord(c):02x}")
        else:
            out.append(c)
    return '"' + "".join(out) + '"'


def struct_order(structs: dict[str, list[list[Any]]]) -> list[str]:
    """Structures with the ones they use first."""
    done: list[str] = []

    def uses(t: Type) -> list[str]:
        if isinstance(t, str):
            return []
        return [t[1]] if t[0] == "rec" else [n for part in t[1:] for n in uses(part)]

    def visit(name: str, active: tuple[str, ...]) -> None:
        if name in active:
            raise Unsupported(f"{name} contains itself")
        if name not in done:
            for _, t in structs[name]:
                for other in uses(t):
                    visit(other, (*active, name))
            done.append(name)

    for name in structs:
        visit(name, ())
    return done


def used_structs(modules: list[dict[str, Any]]) -> dict[str, list[list[Any]]]:
    structs: dict[str, list[list[Any]]] = {}
    for module in modules:
        for name, fields in module["structs"].items():
            if structs.setdefault(name, fields) != fields:
                raise Unsupported(f"the rewrite changes the fields of {name}")
    text = json.dumps([m["fns"] for m in modules])
    keep: set[str] = set()

    def need(t: Type) -> None:
        if isinstance(t, list):
            if t[0] == "rec":
                if t[1] not in keep:
                    keep.add(t[1])
                    for _, f in structs[t[1]]:
                        need(f)
            else:
                for part in t[1:]:
                    need(part)

    for name in structs:
        if f'["rec", "{name}"]' in text or f'"r": "{name}"' in text:
            need(["rec", name])
    return {n: structs[n] for n in structs if n in keep}


# The longest list a program can hold.
LONGEST = {"java": 2147483647, "cpp": 9223372036854775807}


def fits(t: Type, name: str, longest: int, structs: dict[str, list[list[Any]]], depth: int = 0) -> str | None:
    """A proposition that every list inside a value is short enough to exist, or None when it holds no list."""
    if isinstance(t, str):
        return None
    if t[0] == "list":
        item = f"x'{depth}"
        inner = fits(t[1], item, longest, structs, depth + 1)
        return f"(NL.len {name} ≤ {longest}" + (f" ∧ ∀ {item} ∈ {name}, {inner})" if inner else ")")
    if t[0] == "opt":
        item = f"x'{depth}"
        inner = fits(t[1], item, longest, structs, depth + 1)
        return f"(∀ {item}, {name} = some {item} → {inner})" if inner else None
    if t[0] == "rec":
        parts = [fits(ft, f"{name}.{ident(f)}", longest, structs, depth) for f, ft in structs[t[1]]]
    elif t[0] == "tuple":
        parts = [fits(ft, tuple_part(name, i, len(t) - 1), longest, structs, depth) for i, ft in enumerate(t[1:])]
    else:
        return None
    found = [p for p in parts if p]
    return "(" + " ∧ ".join(found) + ")" if found else None


def emit(old: dict[str, Any], new: dict[str, Any]) -> str:
    """The whole statement file for one rewrite."""
    if old["lang"] != new["lang"]:
        raise Unsupported("the rewrite must stay in the same language")
    target = old["target"]
    old_fns = {f["name"]: f for f in old["fns"]}
    new_fns = {f["name"]: f for f in new["fns"]}
    a, b = old_fns[target], new_fns[target]
    if [t for _, t in a["params"]] != [t for _, t in b["params"]] or a["ret"] != b["ret"]:
        raise Unsupported("the rewrite must keep the parameters and the return type")

    shared: list[str] = []
    for f in old["fns"]:
        calls = {n["n"] for n in walk_body(f["body"]) if n.get("k") == "call"}
        if f["name"] != target and new_fns.get(f["name"]) == f and calls - {f["name"]} <= set(shared):
            shared.append(f["name"])

    out = ["import NightLemma", "", "/-! Written by plain code from the source. Do not edit. -/", "", "set_option linter.unusedVariables false", "", "namespace Prog", ""]
    structs = used_structs([old, new])
    for name in struct_order(structs):
        out += [f"structure {ident(name)} (F : Type) where", *(f"  {ident(f)} : {lean_type(t)}" for f, t in structs[name]), ""]
    externs = {**old["externs"], **new["externs"]}
    used = {n["n"] for m in (old, new) for f in m["fns"] for n in walk_body(f["body"]) if n.get("k") == "ext"}
    out.append("/-- Outside functions. The proof must hold whatever they do, as long as equal calls give equal answers. -/")
    out.append("structure Ext (F : Type) where")
    for name in sorted(used):
        spec = externs[name]
        ret = lean_type(spec["ret"])
        arrows = " → ".join([lean_type(t) for t in spec["args"]] + [f"NL.Res {ret}" if spec["raises"] else ret])
        out.append(f"  {ident(name)} : {arrows}")
    script = old["lang"] == "typescript"
    out += ["", "variable {F : Type} [NL.Flt F]" + (" [NL.JsNum F]" if script else ""), ""]

    failing_old, failing_new = failing_functions(old), failing_functions(new)

    def section(space: str, module: dict[str, Any], failing: set[str], keep: Any, names: dict[str, str]) -> None:
        chosen = [f for f in module["fns"] if keep(f["name"])]
        if not chosen:
            return
        out.extend([f"namespace {space}", ""])
        for f in chosen:
            out.extend([FunctionEmitter(module, failing, names).function(f), ""])
        out.extend([f"end {space}", ""])

    def names(space: str, fns: dict[str, Any]) -> dict[str, str]:
        return {n: f"{'Shared' if n in shared else space}.{ident(n)}" for n in fns}

    section("Shared", old, failing_old, lambda n: n in shared, names("Old", old_fns))
    section("Old", old, failing_old, lambda n: n not in shared, names("Old", old_fns))
    section("New", new, failing_new, lambda n: n not in shared, names("New", new_fns))

    params = " ".join(f"({ident(n)} : {lean_type(t)})" for n, t in a["params"])
    args = " ".join(ident(n) for n, _ in a["params"])
    left, right = f"New.{ident(target)} E {args}", f"Old.{ident(target)} E {args}"
    fail_new, fail_old = target in failing_new, target in failing_old
    premises: list[str] = []
    if old["lang"] in LONGEST:
        for name, t in a["params"]:
            size = fits(t, ident(name), LONGEST[old["lang"]], structs)
            if size:
                premises.append(size)
    if fail_old and any(n.get("op") == "ipowv" for f in old["fns"] for n in walk_body(f["body"])):
        premises.append(f'{right} ≠ .error (.other "fraction")')
    given = old.get("given") or {}
    for name, values in given.items():
        premises.append("(" + " ∨ ".join(f"{ident(name)} = {v}" for v in values) + ")")
    if old["lang"] == "cpp" and fail_old:
        premises.append(f"{right} ≠ .error .ub")
    if old["lang"] != "typescript":
        if fail_new and not fail_old:
            goal = f"{left} = .ok ({right})"
        elif fail_old and not fail_new:
            goal = f"(.ok ({left}) : NL.Res _) = {right}"
        else:
            goal = f"{left} = {right}"
    else:
        lift = [f"({s})" if f else f"(.ok ({s}) : NL.Res _)" for s, f in ((left, fail_new), (right, fail_old))]
        goal = f"{lift[0]} = {lift[1]} ∧ {lift[1]} ≠ .error .undef"
    limits = {
        "java": " Java arrays and lists hold at most 2147483647 items.",
        "cpp": " C++ vectors hold fewer than 2^63 items, and where the old code has undefined behaviour the new code may do anything.",
    }
    out += [
        "/-- For every kind of float, every behaviour of the outside functions and every input, the new version",
        f"gives exactly what the old one gives, errors included.{limits.get(old['lang'], '')}{' Inputs where the old version raises to a negative power are left out.' if any('fraction' in p for p in premises) else ''}{''.join(f' It only speaks of calls where {n} is one of {v}.' for n, v in given.items())} -/",
        f"def Statement : Prop :=\n  ∀ (F : Type) [NL.Flt F] {'[NL.JsNum F] [NL.JsLaws F] ' if script else ''}(E : Ext F) {params},\n    {' → '.join([*premises, goal]) if premises else goal}",
        "",
        "end Prog",
        "",
    ]
    return "\n".join(out)


def failing_functions(module: dict[str, Any]) -> set[str]:
    """Functions whose Lean version is in `Res`: they can fail, or a loop in them can stop early."""
    failing = partial_functions(module)
    changed = True
    while changed:
        changed = False
        for f in module["fns"]:
            if f["name"] in failing:
                continue
            body = list(walk_body(f["body"]))
            early = any(n.get("s") == "while" or (n.get("s") == "for" and leaves(n["body"], ("break", "ret"))) for n in body)
            if early or any(n.get("k") == "call" and n["n"] in failing for n in body):
                failing.add(f["name"])
                changed = True
    return failing
