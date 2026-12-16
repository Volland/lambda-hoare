#!/usr/bin/env python3
"""Generate the random differential suite of M1 (fixed seed, standard library only).

Writes tests/Differential/Gen.lean: about 200 LHL programs in LHL.Notation, each with an entry
input, a havoc oracle and a fuel, plus 1000 random expressions over random states. The programs
use only declared names and call procedures with the right arity, so `LHL.checkProgram` accepts
them (the generated file checks this with `#guard`). Weights aim every BigStep constructor and
the BitVec boundaries 0, ±1, 2^(w-1)-1, -2^(w-1), 2^w-1.

  python3 -I scripts/gen-random-programs.py [--seed N] [--programs N] [--exprs N]
"""
import pathlib
import random
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "tests" / "Differential" / "Gen.lean"
GLOBALS = ["g0", "g1", "n"]
ARRAYS = ["a0", "a1"]
WIDTHS = [1, 4, 8, 16, 32, 64]
IBOPS = ["+", "-", "*", "/", "%"]
ICMPS = ["==?", "!=?", "<?", "<=?", ">?", ">=?"]
BVBIN = ["add", "sub", "mul", "udiv", "urem", "sdiv", "srem", "band", "bor", "xor", "shl", "lshr", "ashr"]
BVUN = ["neg", "compl"]
BVCMP = ["eq", "ne", "ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge"]


def lit(v: int) -> str:
    return f"({v} : Expr)" if v >= 0 else f"(-{-v} : Expr)"


class Gen:
    def __init__(self, rng: random.Random):
        self.r = rng

    def boundary(self, w: int) -> int:
        return self.r.choice([0, 1, -1, 2, 2 ** (w - 1) - 1, -(2 ** (w - 1)), 2 ** w - 1, 2 ** w, self.r.randint(-300, 300)])

    def small(self) -> int:
        return self.r.choice([0, 1, -1, 2, 3, -7, 5, 10, self.r.randint(-20, 20)])

    def expr(self, locs, depth, arrays=True) -> str:
        r = self.r
        if depth <= 0 or r.random() < 0.3:
            ks = ["lit", "glob"] + (["loc"] if locs else [])
            k = r.choice(ks)
            if k == "lit":
                return lit(self.small())
            if k == "glob":
                return f'(G "{r.choice(GLOBALS)}")'
            return f'(V "{r.choice(locs)}")'
        k = r.choices(["ibin", "neg", "aread", "bv"], [5, 1, 2 if arrays else 0, 3])[0]
        if k == "ibin":
            return f"({self.expr(locs, depth - 1, arrays)} {r.choice(IBOPS)} {self.expr(locs, depth - 1, arrays)})"
        if k == "neg":
            return f"(-{self.expr(locs, depth - 1, arrays)})"
        if k == "aread":
            return f'(A "{r.choice(ARRAYS)}" {self.expr(locs, depth - 1, arrays)})'
        return self.bvexpr(locs, depth, arrays)

    def bvexpr(self, locs, depth, arrays=True) -> str:
        r = self.r
        w = r.choice(WIDTHS)
        k = r.choices(["lit", "cast", "scast", "un", "bin"], [2, 1, 1, 1, 4])[0]
        if k == "lit":
            return f"(BV.lit {w} ({self.boundary(w)}))"
        sub = (lambda: self.expr(locs, depth - 1, arrays)) if r.random() < 0.5 else (lambda: f"(BV.lit {w} ({self.boundary(w)}))")
        if k == "cast":
            return f"(BV.cast {w} {sub()})"
        if k == "scast":
            return f"(BV.scast {w} {sub()})"
        if k == "un":
            return f"(BV.{r.choice(BVUN)} {w} {sub()})"
        op = r.choice(BVBIN)
        if op in ("shl", "lshr", "ashr"):
            # LHL's compiled evaluator panics (Nat.shiftl) on huge shift amounts: keep them
            # at the width boundaries, where the semantics changes.
            amt = r.choice([0, 1, w - 1, w, w + 1] + ([2 ** w - 1] if w <= 16 else []))
            return f"(BV.{op} {w} {sub()} (BV.lit {w} {amt}))"
        return f"(BV.{op} {w} {sub()} {sub()})"

    def bexpr(self, locs, depth) -> str:
        r = self.r
        if depth <= 0 or r.random() < 0.4:
            k = r.choices(["cmp", "bvcmp", "tt", "ff"], [6, 2, 1, 1])[0]
            if k == "tt":
                return "BExpr.tt"
            if k == "ff":
                return "BExpr.ff"
            if k == "cmp":
                return f"({self.expr(locs, 1)} {r.choice(ICMPS)} {self.expr(locs, 1)})"
            w = r.choice(WIDTHS)
            return f"(BV.{r.choice(BVCMP)} {w} {self.expr(locs, 1)} {self.expr(locs, 1)})"
        k = r.choice(["not", "and", "or"])
        if k == "not":
            return f"(!? {self.bexpr(locs, depth - 1)})"
        op = "&&?" if k == "and" else "||?"
        return f"({self.bexpr(locs, depth - 1)} {op} {self.bexpr(locs, depth - 1)})"

    def cmd(self, locs, procs, depth, in_proc, loopvar=None) -> str:
        r = self.r
        kinds = ["lassign", "gassign", "store", "havocL", "havocG", "assert", "assume", "skip", "ret"]
        weights = [6, 3, 3, 1, 1, 2, 1, 1, 0.4]
        if in_proc:
            kinds.append("retv"); weights.append(1.2)
        if procs:
            kinds += ["call", "lcall"]; weights += [1.5, 2]
        if depth > 0:
            kinds += ["seq", "ite", "while"]; weights += [5, 3, 2.5]
        k = r.choices(kinds, weights)[0]
        x = r.choice(locs) if locs else None
        if k == "lassign" and x:
            return f'"{x}" ::= {self.expr(locs, 2)}'
        if k in ("lassign", "gassign"):
            return f'G "{r.choice(GLOBALS[:2])}" ::= {self.expr(locs, 2)}'
        if k == "store":
            return f'A "{r.choice(ARRAYS)}" {self.expr(locs, 1)} ::= {self.expr(locs, 2)}'
        if k == "havocL" and x:
            return f'HAVOC "{x}"'
        if k in ("havocL", "havocG"):
            return f'HAVOCG "{r.choice(GLOBALS[:2])}"'
        if k == "assert":
            return f"ASSERT {self.bexpr(locs, 1)}"
        if k == "assume":
            return f"ASSUME {self.bexpr(locs, 1)}"
        if k == "skip":
            return "SKIP"
        if k == "ret":
            return "RET"
        if k == "retv":
            return f"RETURN {self.expr(locs, 2)}"
        if k in ("call", "lcall"):
            name, arity = r.choice(procs)
            args = ", ".join(self.expr(locs, 1) for _ in range(arity))
            if k == "lcall" and x:
                return f'"{x}" ::= CALL "{name}" [{args}]'
            return f'CALL "{name}" [{args}]'
        if k == "seq":
            return f"({self.cmd(locs, procs, depth - 1, in_proc)} ;; {self.cmd(locs, procs, depth - 1, in_proc)})"
        if k == "ite":
            return f"IF {self.bexpr(locs, 1)} ({self.cmd(locs, procs, depth - 1, in_proc)}) ({self.cmd(locs, procs, depth - 1, in_proc)})"
        # while: mostly a counted loop over a local, sometimes an arbitrary guard
        if x and r.random() < 0.75:
            bound = self.r.randint(0, 5)
            body = self.cmd(locs, procs, depth - 1, in_proc)
            if r.random() < 0.2:  # a return from inside the loop: while_true_ret
                exit_ = f"RETURN {self.expr(locs, 1)}" if in_proc else "RET"
                body = f"(IF ({lit(r.randint(0, 3))} <? (V \"{x}\")) ({exit_}) (SKIP) ;; {body})"
            return f'("{x}" ::= 0 ;; WHILE (V "{x}" <? {lit(bound)}) ({body} ;; "{x}" ::= V "{x}" + 1))'
        return f"WHILE {self.bexpr(locs, 1)} ({self.cmd(locs, procs, depth - 1, in_proc)})"

    def program(self, i: int):
        r = self.r
        procs = []
        decls = []
        for j in range(r.choice([0, 1, 1, 2])):
            name = f"p{j}"
            arity = r.choice([0, 1, 2])
            params = [f"u{k}" for k in range(arity)]
            locs = params + ["w"]
            body = self.cmd(locs, list(procs), r.choice([1, 2]), True)
            if r.random() < 0.75:  # most callees return a value: lcall_ok
                body = f"({body} ;; RETURN {self.expr(locs, 1, arrays=False)})"
            procs.append((name, arity))
            decls.append(f'("{name}", proc [{", ".join(chr(34) + p + chr(34) for p in params)}] ["w"] ({body}))')
        locs = ["x", "y"]
        body = self.cmd(locs, procs, r.choice([2, 3, 3, 4]), False)
        decls.append(f'("main", proc [] ["x", "y"] ({body}))')
        sizes = [r.choice(['G "n"', lit(r.randint(0, 4)), '(G "n" + (1 : Expr))']) for _ in ARRAYS]
        arrays = ", ".join(f'("{a}", {s})' for a, s in zip(ARRAYS, sizes))
        src = (f"def gen{i:03d} : Program where\n"
               f"  ints := [{', '.join(chr(34) + g + chr(34) for g in GLOBALS)}]\n"
               f"  arrays := [{arrays}]\n"
               f"  procs := [{(', ' + chr(10) + '            ').join(decls)}]\n"
               f'  main := "main"\n')
        n = r.choice([0, 1, 2, 3, 4])
        globals = [("n", n), ("g0", self.small()), ("g1", self.small())]
        arrs = [(a, [self.small() for _ in range(r.randint(0, 5))]) for a in ARRAYS]
        havoc = [self.small() for _ in range(r.choice([0, 1, 2, 4]))]
        fuel = r.choice([3, 8, 20, 40, 80])
        return src, globals, arrs, havoc, fuel

    def ecase(self):
        r = self.r
        locs = ["x", "y"]
        e = self.expr(locs, r.choice([1, 2, 3, 4]))
        gs = [(g, self.small()) for g in GLOBALS if r.random() < 0.8]
        ls = [(x, self.small()) for x in locs if r.random() < 0.8]
        ars = [(a, [self.small() for _ in range(r.randint(0, 4))]) for a in ARRAYS if r.random() < 0.8]
        return e, gs, ls, ars


def pairs(l):
    return "[" + ", ".join(f'("{k}", {v})' for k, v in l) + "]"


def chunked(out, name, ty, items, size=50):
    """Long list literals exceed Lean's recursion depth: define them in chunks."""
    parts = []
    for k in range(0, len(items), size):
        part = f"{name}{k // size}"
        parts.append(part)
        out.append(f"def {part} : List {ty} := [\n" + ",\n".join(items[k:k + size]) + " ]")
        out.append("")
    out.append(f"def {name} : List {ty} := " + " ++ ".join(parts))


def main(argv) -> int:
    seed = int(argv[argv.index("--seed") + 1]) if "--seed" in argv else 20261216
    nprog = int(argv[argv.index("--programs") + 1]) if "--programs" in argv else 200
    nexpr = int(argv[argv.index("--exprs") + 1]) if "--exprs" in argv else 1000
    g = Gen(random.Random(seed))
    out = ["-- Generated by scripts/gen-random-programs.py (seed " + str(seed) + "); do not edit.",
           "import Differential.Harness", "",
           "namespace LambdaHoare.Test.Gen", "open LHL LHL.Interp LambdaHoare.Test", ""]
    cases = []
    for i in range(nprog):
        src, gs, ars, hs, fuel = g.program(i)
        out.append(src)
        cases.append(f'  {{ name := "gen{i:03d}", prog := gen{i:03d}, globals := {pairs(gs)}, '
                     f'arrays := {pairs(ars)}, havoc := {hs}, fuel := {fuel} }}')
    out.append("def genPrograms : List Program := [" + ", ".join(f"gen{i:03d}" for i in range(nprog)) + "]")
    out.append("")
    out.append("-- every generated program is well formed")
    out.append("#guard genPrograms.all checkProgram")
    out.append("")
    chunked(out, "genCases", "Case", cases)
    out.append("")
    ecs = []
    for _ in range(nexpr):
        e, gs, ls, ars = g.ecase()
        ecs.append(f"  {{ e := {e}, globals := {pairs(gs)}, locals := {pairs(ls)}, arrays := {pairs(ars)} }}")
    chunked(out, "genExprs", "ECase", ecs)
    out.append("")
    out.append("end LambdaHoare.Test.Gen")
    OUT.write_text("\n".join(out) + "\n")
    print(f"wrote {OUT.relative_to(ROOT)}: {nprog} programs, {nexpr} expressions, seed {seed}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
