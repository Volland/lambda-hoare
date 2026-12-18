"""Generate R1b's uniqueness theorems (rust/LambdaHoareRust/Det.lean) from the LF signature.

1. Modes. A groundness analysis over rust/elpi/lh_rs_sig.elpi, read in search order
   ([[decisions#LF premises are written in search order]]), starts from `exec` (fntable, stmt, st
   in; outcome out) and gives each judgment reachable from it the positions that are ground at
   all its call sites: its inputs. An input becomes an output when the judgment's clauses still
   ground it from the other inputs and no two clauses overlap on those inputs; OVERRIDE lists the
   judgments that are functional although their clauses overlap. Every clause is then checked
   well-moded.
2. Theorems. For each judgment with outputs, `J.det : J ins outs → J ins outs' → outs = outs'`,
   proved per mutual block of the export by `det_rec` (the block's recursors, minor premises
   shared) and `det_tac` (inversion, the uniqueness theorems of the judgments it calls, induction
   hypotheses and the forward lemmas in FWD, from DetFacts.lean or LATE). LATE facts need some
   `J.det` themselves; each is emitted before the first block that uses it.

The generated file is untrusted: the kernel checks every theorem.

Usage: python3 -I scripts/gen-exec-facts.py [--check] [--modes]

It also writes rust/LambdaHoareRust/ExecFn.lean, the proof-carrying interpreter (`J?` per moded
judgment) behind `exec?`.
"""
# @tg: implements:: [[openspec:rs-semantics#Exec is deterministic and fuel-adequate]]
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SIG = ROOT / "rust" / "elpi" / "lh_rs_sig.elpi"
EXPORT = ROOT / "rust" / "LambdaHoareRust" / "Llbc.lean"
OUT = ROOT / "rust" / "LambdaHoareRust" / "Det.lean"
OUT_FN = ROOT / "rust" / "LambdaHoareRust" / "ExecFn.lean"

# The fuel each helper judgment (outside the `exec` block) starts with: a bound on the height of
# its derivations, far above what any value of the semantics needs (bit strings are at most 128
# bits long), so that `exec?`'s fuel counts the `exec` block's nesting only.
HELPER_FUEL = 100000

ENTRY = ("exec", {0, 1, 2})

# Judgments that are functional although two of their clauses overlap on the inputs.
OVERRIDE = {"nsmem": {0, 1}}  # nsmem_hit and nsmem_miss are told apart by `nne`

ISMIN_NOT_NONMIN = """/-- No value is both the signed minimum and not it: `smag_diff_min` and `smag_diff_ovf` (and
`minq_min` and `minq_neg`) never both apply. -/
theorem Ismin.not_nonmin {A : Bits} (h : Ismin A) (h' : Nonmin A) : False := by
  cases h; cases h'; det_tac [Nonzero.not_iszero]
"""
ITYNE_IRREFL = """/-- `ityne` is irreflexive (it compares the types' numbers with `nne`). -/
theorem Ityne.irrefl {T : Ity} (h : Ityne T T) : False := by
  cases h <;> det_tac [Nne.irrefl]
"""
EQ_INT_OK = """/-- `==` on two integers of one type always answers: `bin2` never faults on it. -/
theorem Bin2.eq_int_ok {T : Ity} {X Y : Bits} {K : Fault}
    (h : Bin2 .bo_eq (.sc_int T X) (.sc_int T Y) (.br_flt K)) : False := by
  cases h <;> det_tac [Ityne.irrefl]

/-- An integer's scalar view is the integer. -/
theorem Scal.int_eq {T : Ity} {X : Bits} {C : Scv} (h : Scal (.v_int T X) C) :
    C = .sc_int T X :=
  Scal.det h .scal_int

/-- `binv bo_eq` never faults on two integers of one type: `bok_int` and `bok_bad` never both
apply. -/
theorem Binv.eq_int_ok {T : Ity} {X Y : Bits} {K : Fault}
    (h : Binv .bo_eq (.v_int T X) (.v_int T Y) (.br_flt K)) : False := by
  cases h; det_tac [Scal.int_eq, Bin2.eq_int_ok]
"""

# Per judgment (export name): forward lemmas for its block, and the LATE facts they need.
NNE, NZ = ["Nne.irrefl"], ["Nonzero.not_iszero"]
FWD = {
    "Smag": (["Ismin.msb", "Ismin.not_nonmin"], [ISMIN_NOT_NONMIN]),
    "Minq": (["Ismin.msb", "Ismin.not_nonmin"], [ISMIN_NOT_NONMIN]),
    "Nsmem": (NNE, []),
    "Tv": (NNE, []),
    "Vat": (NNE + NZ, []),
    "Vset": (NNE + NZ, []),
    "Obst": (NNE + NZ, []),
    "Lookup_fn": (NNE, []),
    "Arith": (NZ, []),
    "Shok": (["Nlt.not_nge", "Bval.not_bigbits"], []),
    "Bin2": (["Ityne.irrefl"], [ITYNE_IRREFL]),
    "Veq2": (["Ityne.irrefl"], [ITYNE_IRREFL]),
    "Iteq": (["Ityne.irrefl"], [ITYNE_IRREFL]),
    "Bok": (["Binv.eq_int_ok"], [ITYNE_IRREFL, EQ_INT_OK]),
    "Bapp": (["Bwrap.not_bovf"], []),
}


# ---- the signature -------------------------------------------------------------------------------

def tokens(s):
    return re.findall(r"\(|\)|[A-Za-z_][A-Za-z0-9_']*", s)


def parse(ts, i=0):
    """An application `h a1 … an` as the list [h, a1, …, an]; parenthesised arguments nest."""
    items = []
    while i < len(ts) and ts[i] != ")":
        if ts[i] == "(":
            t, i = parse(ts, i + 1)
            items.append(t)
            i += 1
        else:
            items.append(ts[i])
            i += 1
    return items, i


def fv(t):
    if isinstance(t, str):
        return {t} if t[0].isupper() else set()
    return set().union(set(), *map(fv, t))


def signature():
    """Arities of the families of kind `… -> type` and the clauses, as lists of goals."""
    src = re.sub(r"/\*.*?\*/", "", SIG.read_text(), flags=re.S)
    src = "\n".join(line.split("%", 1)[0] for line in src.split("\n"))
    arity, clauses = {}, []
    for s in (s.strip() for s in re.split(r"\.\s*(?:\n|$)", src)):
        m = re.match(r"^(\w+)\s*:\s*(.*)$", s, re.S)
        if not m:
            continue
        name, body = m.groups()
        parts = [p.strip() for p in body.split("->")]
        if parts[-1] == "type" and "<-" not in body:
            arity[name] = len(parts) - 1
        elif "<-" in body or "->" not in body:
            clauses.append((name, [parse(tokens(g))[0] for g in body.split("<-")]))
    return arity, clauses


# ---- modes ---------------------------------------------------------------------------------------

def walk(t, s):
    while isinstance(t, str) and t[0].isupper() and t in s:
        t = s[t]
    return t


def unify(a, b, s):
    a, b = walk(a, s), walk(b, s)
    if isinstance(a, list) and len(a) == 1:
        a = a[0]
    if isinstance(b, list) and len(b) == 1:
        b = b[0]
    if isinstance(a, str) and a[0].isupper():
        s[a] = b
        return True
    if isinstance(b, str) and b[0].isupper():
        s[b] = a
        return True
    if isinstance(a, str) or isinstance(b, str):
        return a == b
    return len(a) == len(b) and all(unify(x, y, s) for x, y in zip(a, b))


def rename(t, k):
    if isinstance(t, str):
        return t + "#" + k if t[0].isupper() else t
    return [rename(x, k) for x in t]


def modes(arity, clauses):
    """The input positions of each judgment reachable from ENTRY."""
    judg = {f for f in arity if any(ts[0][0] == f for _, ts in clauses)}
    ins = {ENTRY[0]: set(ENTRY[1])}
    changed = True
    while changed:
        changed = False
        for f in list(ins):
            for _, ts in clauses:
                h = ts[0]
                if h[0] != f:
                    continue
                g = set().union(set(), *[fv(h[1 + i]) for i in ins[f]])
                for p in ts[1:]:
                    if p[0] in judg:
                        pat = {i for i, a in enumerate(p[1:]) if fv(a) <= g}
                        new = pat if p[0] not in ins else ins[p[0]] & pat
                        if new != ins.get(p[0]):
                            ins[p[0]] = new
                            changed = True
                    g |= fv(p[1:])

    def wellmoded(f, inp):
        for _, ts in clauses:
            h = ts[0]
            if h[0] != f:
                continue
            g = set().union(set(), *[fv(h[1 + i]) for i in inp])
            for p in ts[1:]:
                if p[0] in ins:
                    pin = inp if p[0] == f else ins[p[0]]
                    if not set().union(set(), *[fv(p[1 + i]) for i in pin]) <= g:
                        return False
                elif p[0] in judg:
                    return False
                g |= fv(p[1:])
            if not set().union(set(), *[fv(h[1 + i]) for i in range(arity[f]) if i not in inp]) <= g:
                return False
        return True

    def disjoint(f, inp):
        heads = [ts[0] for _, ts in clauses if ts[0][0] == f]
        for i in range(len(heads)):
            for j in range(i + 1, len(heads)):
                s = {}
                if all(unify(rename(heads[i][1 + p], "1"), rename(heads[j][1 + p], "2"), s) for p in sorted(inp)):
                    return False
        return True

    changed = True
    while changed:
        changed = False
        for f in sorted(ins):
            for i in sorted(ins[f], reverse=True):
                if len(ins[f]) > 1 and wellmoded(f, ins[f] - {i}) and disjoint(f, ins[f] - {i}):
                    ins[f] = ins[f] - {i}
                    changed = True
    for f, v in OVERRIDE.items():
        ins[f] = set(v)
    bad = [name for name, ts in clauses if ts[0][0] in ins and not wellmoded(ts[0][0], ins[ts[0][0]])]
    if bad:
        sys.exit(f"gen-exec-facts: ill-moded clauses: {bad}")
    return ins


# ---- theorems ------------------------------------------------------------------------------------

def families():
    """The export's judgments in order, with argument types and mutual block."""
    out, block, n = [], None, 0
    for line in EXPORT.read_text().split("\n"):
        if line.startswith("mutual"):
            n += 1
            block = n
        elif line.startswith("end") and block is not None:
            block = None
        m = re.match(r"inductive (\w+) : (.*) → Prop where", line)
        if m:
            out.append((m.group(1), [t.strip() for t in m.group(2).split(" → ")], block or ("single", m.group(1))))
    return out


def lf_name(name):
    return name[0].lower() + name[1:]


def generate():
    arity, clauses = signature()
    ins = modes(arity, clauses)
    blocks = []
    for name, tys, block in families():
        key = lf_name(name)
        if key not in ins:
            continue
        inp = ins[key]
        outs = [i for i in range(len(tys)) if i not in inp]
        if not outs:
            continue
        if blocks and blocks[-1][0] == block:
            blocks[-1][1].append((name, tys, inp, outs))
        else:
            blocks.append((block, [(name, tys, inp, outs)]))
    out = [
        "import LambdaHoareRust.DetFacts",
        "import LambdaHoareRust.DetTac",
        "",
        "/-!",
        "Uniqueness of every judgment reachable from `exec`, given its inputs. Generated by",
        "scripts/gen-exec-facts.py from rust/elpi/lh_rs_sig.elpi; do not edit. Untrusted: the kernel",
        "checks every theorem.",
        "-/",
        "",
        "namespace LambdaHoare.Rust.Llbc",
        "",
    ]
    emitted = set()
    count = 0
    for _, members in blocks:
        fw = sorted({f for name, *_ in members for f in FWD.get(name, ([], []))[0]})
        for name, *_ in members:
            for pre in FWD.get(name, ([], []))[1]:
                if pre not in emitted:
                    out.append(pre)
                    emitted.add(pre)
        conj = []
        for name, tys, inp, outs in members:
            n = len(tys)
            binders = " ".join(f"(a{i} : {tys[i]})" for i in range(n))
            obinders = " ".join(f"(b{i} : {tys[i]})" for i in outs)
            other = " ".join(f"a{i}" if i in inp else f"b{i}" for i in range(n))
            eqs = " ∧ ".join(f"a{i} = b{i}" for i in outs)
            conj.append(f"(∀ {binders}, {name} {' '.join(f'a{i}' for i in range(n))} →\n"
                        f"      ∀ {obinders}, {name} {other} → {eqs})")
        first = members[0][0]
        fwtxt = f" [{', '.join(fw)}]" if fw else ""
        out.append(f"theorem {first}.det_block :\n    " + " ∧\n    ".join(conj) + " := by")
        out.append("  det_rec")
        out.append(f"  all_goals (intros; first | trivial | (rename_i h2; cases h2 <;> det_tac{fwtxt}))")
        out.append("")
        for k, (name, tys, inp, outs) in enumerate(members):
            proj = ".2" * k + (".1" if k < len(members) - 1 else "")
            n = len(tys)
            bi = " ".join(f"{{x{i} : {tys[i]}}}" for i in sorted(inp))
            bo = " ".join(f"{{y{i} y{i}' : {tys[i]}}}" for i in outs)
            a1 = " ".join(f"x{i}" if i in inp else f"y{i}" for i in range(n))
            a2 = " ".join(f"x{i}" if i in inp else f"y{i}'" for i in range(n))
            eqs = " ∧ ".join(f"y{i} = y{i}'" for i in outs)
            out.append(f"/-- `{lf_name(name)}` is functional in its inputs "
                       f"{', '.join(str(i + 1) for i in sorted(inp))} (arguments counted from 1). -/")
            out.append(f"theorem {name}.det {bi} {bo}\n    (h1 : {name} {a1}) (h2 : {name} {a2}) : {eqs} :=\n"
                       f"  {first}.det_block{proj} {' '.join(['_'] * n)} h1 {' '.join(['_'] * len(outs))} h2")
            out.append("")
            count += 1
    out.append("end LambdaHoare.Rust.Llbc")
    return "\n".join(out) + "\n", ins, count


# ---- the interpreter ----------------------------------------------------------------------------

class Gen:
    """Lean code of one clause as a term of type `Option (result of its judgment)`."""

    def __init__(self, ins, arity, exec_block):
        self.ins, self.arity, self.exec_block = ins, arity, exec_block
        self.fresh = 0
        # constructor -> number of constructors of its type, from the export
        self.ctors, typ, count = {}, None, {}
        for line in EXPORT.read_text().split("\n"):
            m = re.match(r"inductive (\w+) : Type where", line)
            if m:
                typ = m.group(1)
                continue
            m = re.match(r"  \| (\w+)", line)
            if m and typ:
                self.ctors[m.group(1)] = typ
                count[typ] = count.get(typ, 0) + 1
            elif not line.startswith("  |"):
                typ = None if not line.startswith("inductive") else typ
        self.ctors = {c: count[ty] for c, ty in self.ctors.items()}

    def var(self, v):
        return f"«{v}»"

    def refutable(self, t):
        """Whether a pattern can fail: it has a constructor of a type with several."""
        if isinstance(t, str):
            return not t[0].isupper() and self.ctors.get(t, 2) > 1
        if len(t) == 1:
            return self.refutable(t[0])
        return self.ctors.get(t[0], 2) > 1 or any(self.refutable(x) for x in t[1:])

    def term(self, t, ren):
        """A ground term (all variables bound) as a Lean term; `ren` maps duplicates to originals."""
        if isinstance(t, str):
            return self.var(ren.get(t, t)) if t[0].isupper() else f".{t}"
        if len(t) == 1:
            return self.term(t[0], ren)
        return "(" + " ".join(self.term(x, ren) for x in t) + ")"

    def pattern(self, t, bound, dups):
        """A pattern binding the new variables of `t`; a variable already bound becomes a fresh one,
        recorded in `dups` to be compared after the match."""
        if isinstance(t, str):
            if not t[0].isupper():
                return f".{t}"
            if t in bound:
                self.fresh += 1
                n = f"{t}__{self.fresh}"
                dups.append((t, n))
                return self.var(n)
            bound.add(t)
            return self.var(t)
        if len(t) == 1:
            return self.pattern(t[0], bound, dups)
        return "(" + " ".join(self.pattern(x, bound, dups) for x in t) + ")"

    def eqs(self, dups, body):
        """Compare each duplicate with its original; substitute on equality."""
        for orig, dup in reversed(dups):
            body = f"(match decEq {self.var(orig)} {self.var(dup)} with\n | .isTrue rfl => {body}\n | .isFalse _ => none)"
        return body

    def clause(self, fam, name, ts, fuel_of):
        head, prems = ts[0], ts[1:]
        n = self.arity[fam]
        inp = sorted(self.ins[fam])
        outs = [i for i in range(n) if i not in self.ins[fam]]
        bound, dups = set(), []
        pats = [self.pattern(head[1 + i], bound, dups) for i in inp]
        refutable = any(self.refutable(head[1 + i]) for i in inp)
        # build the body from the inside out: first the premises' code, in order
        steps = []
        for k, p in enumerate(prems):
            pf, pa = p[0], p[1:]
            pin = sorted(self.ins[pf])
            pout = [i for i in range(len(pa)) if i not in self.ins[pf]]
            args = " ".join(self.term(pa[i], {}) for i in pin)
            pd = []
            opats = [self.pattern(pa[i], bound, pd) for i in pout]
            call = f"{cap(pf)}? {fuel_of(pf)} {args}".rstrip()
            pat = f"some ⟨{', '.join(opats + [f'h{k}'])}⟩"
            steps.append((call, pat, pd))
        proofs = " ".join(f"h{k}" for k in reversed(range(len(prems))))
        ctor = f"{cap(fam)}.{name}"
        outterms = [self.term(head[1 + i], {}) for i in outs]
        body = f"some ⟨{', '.join(outterms + [f'({ctor} {proofs})' if proofs else ctor])}⟩"
        for call, pat, pd in reversed(steps):
            body = f"(match {call} with\n | {pat} => {self.eqs(pd, body)}\n | _ => none)"
        body = self.eqs(dups, body)
        if not inp:
            return body
        disc = ", ".join(f"x{i}" for i in inp)
        alt = f"\n | {', '.join('_' for _ in inp)} => none" if refutable else ""
        return f"(match {disc} with\n | {', '.join(pats)} => {body}{alt})"


def cap(name):
    return name[0].upper() + name[1:]


def generate_fn():
    arity, clauses = signature()
    ins = modes(arity, clauses)
    fams = families()
    exec_block = next(b for name, _, b in fams if name == "Exec")
    in_exec = {lf_name(name) for name, _, b in fams if b == exec_block}
    by_fam = {}
    for name, ts in clauses:
        by_fam.setdefault(ts[0][0], []).append((name, ts))
    out = [
        "import LambdaHoareRust.Llbc",
        "",
        "/-!",
        "A proof-carrying interpreter of the LLBC semantics: for each judgment reachable from `exec`,",
        "`J? fuel ins` tries `J`'s clauses in order, as ELPI's search does, and returns the outputs with",
        "the derivation, or `none` when no clause applies within the fuel. Generated by",
        "scripts/gen-exec-facts.py from rust/elpi/lh_rs_sig.elpi; do not edit. Untrusted: every",
        "derivation it returns is checked by Lean's type checker.",
        "",
        "Fuel bounds the nesting of judgments. The judgments of `exec`'s block (statements, loops,",
        f"calls) pass their own fuel on; a helper judgment called from it starts with {HELPER_FUEL}.",
        "-/",
        "",
        "set_option linter.unusedVariables false",
        "set_option maxRecDepth 4096",
        "",
        "namespace LambdaHoare.Rust.Llbc",
        "",
    ]
    for line in EXPORT.read_text().split("\n"):
        m = re.match(r"inductive (\w+) : Type where", line)
        if m:
            out.append(f"deriving instance DecidableEq for {m.group(1)}")
    out.append("")
    cur = None
    gen = Gen(ins, arity, in_exec)
    for name, tys, block in fams:
        key = lf_name(name)
        if key not in ins:
            continue
        if block != cur:
            if isinstance(cur, int):
                out.append("end\n")
            if isinstance(block, int):
                out.append("mutual")
            cur = block
        inp = sorted(ins[key])
        outs = [i for i in range(len(tys)) if i not in ins[key]]
        args = " ".join(f"x{i}" if i in ins[key] else f"y{i}" for i in range(len(tys)))
        if outs:
            res = "".join(f"(y{i} : {tys[i]}) ×' " for i in outs) + f"{name} {args}"
        else:
            res = f"PLift ({name} {args})"
        sig = " → ".join([f"(x{i} : {tys[i]})" for i in inp] + [f"Option ({res})"])
        mine = key in in_exec

        def fuel_of(pf, mine=mine):
            return "n" if (pf in in_exec) == mine or not mine else str(HELPER_FUEL)

        alts = [gen.clause(key, cname, ts, lambda pf: "n" if (pf in in_exec) or not mine else str(HELPER_FUEL))
                for cname, ts in by_fam.get(key, [])]
        body = "\n  <|> ".join(alts) if alts else "none"
        out.append(f"/-- `{key}`'s clauses, in order. -/")
        out.append(f"def {name}? : Nat → {sig}")
        out.append(f"  | 0{''.join(', _' for _ in inp)} => none")
        out.append(f"  | n + 1{''.join(f', x{i}' for i in inp)} =>")
        out.append("    " + body.replace("\n", "\n    "))
        out.append("")
    if isinstance(cur, int):
        out.append("end\n")
    out.append("end LambdaHoare.Rust.Llbc")
    return "\n".join(out) + "\n"


def main():
    text, ins, count = generate()
    if "--modes" in sys.argv:
        for f in sorted(ins):
            print(f, sorted(ins[f]))
        return
    fn = generate_fn()
    if "--check" in sys.argv:
        for path, want in ((OUT, text), (OUT_FN, fn)):
            if not path.exists() or path.read_text() != want:
                sys.exit(f"gen-exec-facts: {path.relative_to(ROOT)} is out of date; run scripts/gen-exec-facts.py")
        print(f"gen-exec-facts: up to date ({count} uniqueness theorems, {len(ins)} interpreter functions)")
        return
    OUT.write_text(text)
    OUT_FN.write_text(fn)
    print(f"gen-exec-facts: wrote {OUT.relative_to(ROOT)} ({count} uniqueness theorems, {len(ins)} judgments moded)")


if __name__ == "__main__":
    main()
