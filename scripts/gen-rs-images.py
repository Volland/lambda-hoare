"""Hand-built LLBC images of the R1 test functions, written in the LF signature's syntax.

Writes rust/tests/Images.lean (the images as `LambdaHoare.Rust.Image` values, for `#lh_rs_run`),
rust/tests/RunTests.lean (`#lh_rs_run` on each, under `#guard_msgs`) and rust/tests/Certified.lean
(`lf_certify` of selected runs: kernel-checked `Exec`/`Fncall` derivations).

The images are written by hand in the shape Charon a6031c2 emits for the Rust source quoted next to
each (rs-translate, R2, will produce them from Charon's output). Untrusted test data.

Usage: python3 -I scripts/gen-rs-images.py [--check]
"""
# @tg: verifies:: [[openspec:rs-conformance#Interpreter over the signature]]
import sys
from pathlib import Path

W = {"i8": 8, "u8": 8, "i16": 16, "u16": 16, "i32": 32, "u32": 32, "i64": 64, "u64": 64,
     "i128": 128, "u128": 128, "isize": 64, "usize": 64}


def bits(n, w):
    n %= 1 << w
    out = "bnil"
    for i in reversed(range(w)):
        out = f"(bc {'k1' if (n >> i) & 1 else 'k0'} {out})"
    return out


def I(t, n): return f"(v_int {t} {bits(n, W[t])})"
def num(n): return "z" if n == 0 else f"(s {num(n - 1)})"


def L(xs, nil="v_nil", cons="v_cons"):
    out = nil
    for x in reversed(xs):
        out = f"({cons} {x} {out})"
    return out


def ops(xs): return L(xs, "ops_nil", "ops_cons")


def seq(*ss):
    out = ss[-1]
    for s in reversed(ss[:-1]):
        out = f"(s_seq {s} {out})"
    return out


def pl(n): return f"(pl_local {num(n)})"
def deref(p): return f"(pl_deref {p})"
def cp(p): return f"(op_copy {p})"
def mv(p): return f"(op_move {p})"
def c(v): return f"(op_const {v})"
def asg(p, rv): return f"(s_assign {p} {rv})"
def use(o): return f"(rv_use {o})"
def st(frames=(), nxt=0, tr="tr_nil"): return f"(st_mk {L(list(frames), 'fr_nil', 'fr_cons')} {num(nxt)} {tr})"
def body(n, b, rest="ft_nil"): return f"(ft_body z {num(n)} {b} {rest})"


UNIT = "(rv_adt z ops_nil)"
RET_UNIT = asg(pl(0), UNIT)
MLOAN_CALLER = L(["v_bot", "(v_mloan z)"])


def sloan_caller(xs, t="u32"):
    return L(["v_bot", f"(v_sloan (ns_cons z ns_nil) (v_array {L([I(t, x) for x in xs])}))"])


# image name -> (Rust source, function table, function names, arguments, entry state, expected)
IMAGES = {}


def image(name, src, table, fns, args, entry, expect):
    IMAGES[name] = dict(src=src, table=table, fns=fns, args=L(args), entry=entry, expect=expect)


# incr: `*x += 1` with overflow checks (Charon: BinOp::Add(OverflowMode::Panic))
incr = seq(asg(deref(pl(1)), f"(rv_bin (bo_add om_panic) {cp(deref(pl(1)))} {c(I('u32', 1))})"), RET_UNIT, "s_return")
for nm, x, exp in (("incr_max", 2**32 - 1, "panicked fk_overflow (rule overflow_panic)"),
                   ("incr_41", 41, "returned v_adt 0 []")):
    image(nm, "fn incr(x: &mut u32) { *x += 1; }", body(2, incr), [("incr", 0)],
          [f"(v_mborrow z {I('u32', x)})"], st([MLOAN_CALLER], 1), exp)

# div
div = seq(asg(pl(0), f"(rv_bin (bo_div om_panic) {cp(pl(1))} {cp(pl(2))})"), "s_return")
for nm, a, b, exp in (("div_7_2", 7, 2, "returned v_int i32 3"), ("div_neg7_2", -7, 2, "returned v_int i32 -3"),
                      ("div_min_neg1", -2**31, -1, "panicked fk_overflow (rule overflow_panic)"),
                      ("div_5_0", 5, 0, "panicked fk_div_zero (rule zdiv_panic)")):
    image(nm, "fn div(a: i32, b: i32) -> i32 { a / b }", body(3, div), [("div", 0)], [I("i32", a), I("i32", b)], st(), exp)

# sh, neg
sh = seq(asg(pl(0), f"(rv_bin (bo_shl om_panic) {cp(pl(1))} {cp(pl(2))})"), "s_return")
image("sh_1_4", "fn sh(a: u32, b: u32) -> u32 { a << b }", body(3, sh), [("sh", 0)], [I("u32", 1), I("u32", 4)], st(),
      "returned v_int u32 16")
image("sh_1_32", "fn sh(a: u32, b: u32) -> u32 { a << b }", body(3, sh), [("sh", 0)], [I("u32", 1), I("u32", 32)], st(),
      "panicked fk_overflow (rule shift_overflow_panic)")
ng = seq(asg(pl(0), f"(rv_un (uo_neg om_panic) {cp(pl(1))})"), "s_return")
image("neg_min", "fn neg(a: i32) -> i32 { -a }", body(2, ng), [("neg", 0)], [I("i32", -2**31)], st(),
      "panicked fk_overflow (rule overflow_panic)")

# wrapping add as an rvalue, and wrapping_add as a builtin call
wr = seq(asg(pl(0), f"(rv_bin (bo_add om_wrap) {c(I('u8', 100))} {c(I('u8', 200))})"), "s_return")
image("wrap_rv", "fn f() -> u8 { 100u8.wrapping_add(200) } // as BinOp::Add(OverflowMode::Wrap)", body(1, wr), [("f", 0)],
      [], st(), "returned v_int u8 44")
w = seq(f"(s_call (s z) {ops([cp(pl(1)), c(I('u8', 200))])} {pl(0)})", "s_return")
image("w_100", "fn w(a: u8) -> u8 { a.wrapping_add(200) }", body(2, w, "(ft_builtin (s z) bi_wadd ft_nil)"),
      [("w", 0)], [I("u8", 100)], st(), "returned v_int u8 44")

# bump: let mut a = 1u32; { let r = &mut a; *r += 2; } a
BUMP_PREFIX = [f"(s_live {num(1)})", asg(pl(1), use(c(I("u32", 1)))), f"(s_live {num(2)})",
               asg(pl(2), f"(rv_ref {pl(1)} bk_mut)")]
bump = seq(*BUMP_PREFIX, asg(deref(pl(2)), f"(rv_bin (bo_add om_panic) {cp(deref(pl(2)))} {c(I('u32', 2))})"),
           asg(pl(0), use(cp(pl(1)))), "s_return")
image("bump", "fn bump() -> u32 { let mut a = 1u32; { let r = &mut a; *r += 2; } a }", body(3, bump), [("bump", 0)],
      [], st(), "returned v_int u32 3")

# unbox
ub = seq(asg(pl(0), f"(rv_bin (bo_add om_panic) {cp('(pl_field ' + deref(pl(1)) + ' z z)')} "
                    f"{cp('(pl_field ' + deref(pl(1)) + ' z (s z))')})"), f"(s_drop {pl(1)})", "s_return")
image("unbox", "fn unbox(b: Box<(u8, u8)>) -> u8 { b.0 + b.1 }", body(2, ub), [("unbox", 0)],
      [f"(v_box (v_adt z {L([I('u8', 3), I('u8', 4)])}))"], st(), "returned v_int u8 7")

# get(xs, i): len = PtrMetadata(xs); assert(i < len, BoundsCheck); xs[i]
GET = seq(asg(pl(3), use(cp(f"(pl_meta {pl(1)})"))), asg(pl(4), f"(rv_bin bo_lt {cp(pl(2))} {cp(pl(3))})"),
          f"(s_assert {mv(pl(4))} k1 fk_bounds)", asg(pl(0), use(cp(f"(pl_index {deref(pl(1))} (s (s z)))"))),
          "s_return")
for nm, i, exp in (("get_in", 1, "returned v_int u32 2"), ("get_oob", 2, "panicked fk_bounds (rule assk_panic)")):
    image(nm, "fn get(xs: &[u32], i: usize) -> u32 { xs[i] }", body(5, GET), [("get", 0)],
          ["(v_sborrow z rp_nil)", I("usize", i)], st([sloan_caller([1, 2])], 1), exp)

# n(xs) = xs.len() through the builtin
nb = seq(f"(s_call (s z) {ops([cp(pl(1))])} {pl(0)})", "s_return")
image("len3", "fn n(xs: &[u32]) -> usize { xs.len() }", body(2, nb, "(ft_builtin (s z) bi_len ft_nil)"), [("n", 0)],
      ["(v_sborrow z rp_nil)"], st([sloan_caller([1, 2, 3])], 1), "returned v_int usize 3")

# moving local 1 and then copying it
mvcp = seq(asg(pl(2), use(mv(pl(1)))), asg(pl(0), use(cp(pl(1)))), "s_return")
image("moved", "hand-built: _2 = move _1; _0 = copy _1; return", body(3, mvcp), [("f", 0)], [I("u32", 5)], st(),
      "stuck (rule read_place_bot)")

# push2: opaque Vec::push (function 1) answered by the trace; vec_pop is function 2
PUSH = seq(asg(pl(2), f"(rv_ref {deref(pl(1))} bk_mut)"),
           f"(s_call (s z) {ops([mv(pl(2)), c(I('u32', 2))])} {pl(3)})", RET_UNIT, "s_return")
PUSH_TABLE = body(4, PUSH, "(ft_opaque (s z) (ft_opaque (s (s z)) ft_nil))")
VEC1 = f"(v_array {L([I('u32', 1)])})"
VEC12 = f"(v_array {L([I('u32', 1), I('u32', 2)])})"


def push_trace(g, x, ret="(r_val (v_adt z v_nil))"):
    args = L([f"(v_mborrow (s z) {VEC1})", I("u32", x)])
    return f"(tr_cons (ev {num(g)} {args} {ret} {L([VEC12])}) tr_nil)"


for nm, tr, exp in (("push2", push_trace(1, 2), "returned v_adt 0 []"),
                    ("push2_pop", push_trace(2, 2), "environment did not answer (rule call_opaque_env)"),
                    ("push2_empty", "tr_nil", "environment did not answer (rule call_opaque_env)"),
                    ("push2_panic", push_trace(1, 2, "r_panic"), "panicked fk_explicit (rule opk_panic)")):
    image(nm, "fn push2(v: &mut Vec<u32>) { v.push(2); }", PUSH_TABLE, [("push2", 0), ("vec_push", 1), ("vec_pop", 2)],
          [f"(v_mborrow z {VEC1})"], st([MLOAN_CALLER], 1, tr), exp)

# e(v) = v.is_empty(): the event shows the vector behind the `&`; `gone` borrows a loan nobody holds
EMPTY = seq(f"(s_call (s z) {ops([cp(pl(1))])} {pl(0)})", "s_return")
for nm, es, loan, exp in (("is_empty", [1], "z", "returned v_bool false"),
                          ("is_empty_other", [], "z", "environment did not answer (rule call_opaque_env)"),
                          ("is_empty_gone", [1], "(s (s z))", "stuck (rule shk_none)")):
    view = L([f"(v_array {L([I('u32', x) for x in es])})"])
    image(nm, "fn e(v: &Vec<u32>) -> bool { v.is_empty() }", body(2, EMPTY, "(ft_opaque (s z) ft_nil)"), [("e", 0)],
          [f"(v_sborrow {loan} rp_nil)"],
          st([sloan_caller([1])], 1, f"(tr_cons (ev (s z) {view} (r_val (v_bool k0)) v_nil) tr_nil)"), exp)

# sum_slice: while i < xs.len() { s += xs[i]; i += 1; } s
LOOP = seq(asg(pl(4), use(cp(f"(pl_meta {pl(1)})"))), asg(pl(5), f"(rv_bin bo_lt {cp(pl(3))} {cp(pl(4))})"),
           f"(s_switch {mv(pl(5))} (s_case (v_bool k1) "
           + seq(asg(pl(6), use(cp(f"(pl_meta {pl(1)})"))), asg(pl(7), f"(rv_bin bo_lt {cp(pl(3))} {cp(pl(6))})"),
                 f"(s_assert {mv(pl(7))} k1 fk_bounds)", asg(pl(8), use(cp(f"(pl_index {deref(pl(1))} (s (s (s z))))"))),
                 asg(pl(2), f"(rv_bin (bo_add om_panic) {cp(pl(2))} {mv(pl(8))})"),
                 asg(pl(3), f"(rv_bin (bo_add om_panic) {cp(pl(3))} {c(I('usize', 1))})"), "(s_continue z)")
           + " (s_default (s_break z))))")
SUM = seq(asg(pl(2), use(c(I("u32", 0)))), asg(pl(3), use(c(I("usize", 0)))), f"(s_loop {LOOP})",
          asg(pl(0), use(mv(pl(2)))), "s_return")
image("sum_slice", "fn sum_slice(xs: &[u32]) -> u32 { let mut s = 0; let mut i = 0; "
      "while i < xs.len() { s += xs[i]; i += 1; } s }", body(9, SUM), [("sum_slice", 0)],
      ["(v_sborrow z rp_nil)"], st([sloan_caller([1, 2, 3])], 1), "returned v_int u32 6")

# get_or_zero: match on the discriminant of an Option<u32>
GOZ = seq(f"(s_switchd {pl(1)} isize (s_case {I('isize', 0)} {asg(pl(0), use(c(I('u32', 0))))} "
          f"(s_case {I('isize', 1)} {asg(pl(0), use(cp(f'(pl_field {pl(1)} (s z) z)')))} s_nomatch)))", "s_return")
for nm, arg, exp in (("goz_some7", f"(v_adt (s z) {L([I('u32', 7)])})", "returned v_int u32 7"),
                     ("goz_none", "(v_adt z v_nil)", "returned v_int u32 0")):
    image(nm, "fn get_or_zero(o: Option<u32>) -> u32 { match o { Some(x) => x, None => 0 } }", body(2, GOZ),
          [("get_or_zero", 0)], [arg], st(), exp)

# spin: loop {}, and an unmatched break
image("spin", "fn spin() -> ! { loop {} }", body(1, "(s_loop s_nop)"), [("spin", 0)], [], st(), None)
image("break3", "hand-built: loop { break 3 }", body(1, "(s_loop (s_break (s (s (s z)))))"), [("f", 0)], [], st(),
      "stuck (rule retc_break)")

def lean_term(s):
    """The ELPI term `s` as a Lean term: each constant becomes a dot-constructor."""
    import re
    return re.sub(r"(?<![\w.])([a-z][A-Za-z0-9_]*)", r".\1", s)


LEAN_TERMS = ("push2_panic", "moved", "get_in")

HEADER = "-- GENERATED by scripts/gen-rs-images.py; do not edit.\n"


def images_lean():
    out = [HEADER, "import LambdaHoareRust\n", "/-! Hand-built LLBC images of the R1 test functions (untrusted test data). -/\n",
           "namespace LambdaHoare.Rust.Images\nopen LambdaHoare.Rust\n"]
    for nm, im in IMAGES.items():
        fns = ", ".join(f'("{f}", {i})' for f, i in im["fns"])
        out.append(f"/-- `{im['src']}` -/\ndef {nm} : Image :=\n  {{ table := \"{im['table']}\"\n    fns := [{fns}]\n"
                   f"    args := \"{im['args']}\"\n    entry := \"{im['entry']}\" }}\n")
    out.append("open LambdaHoare.Rust.Llbc in\n/-! The same images as Lean terms, for theorems that state them. -/")
    for nm in LEAN_TERMS:
        im = IMAGES[nm]
        out.append(f"open LambdaHoare.Rust.Llbc in\ndef {nm}.table : Fntable := {lean_term(im['table'])}")
        out.append(f"open LambdaHoare.Rust.Llbc in\ndef {nm}.args : Val := {lean_term(im['args'])}")
        out.append(f"open LambdaHoare.Rust.Llbc in\ndef {nm}.entry : St := {lean_term(im['entry'])}\n")
    out.append(f"open LambdaHoare.Rust.Llbc in\ndef moved.body : Stmt := {lean_term(mvcp)}")
    out.append(f"open LambdaHoare.Rust.Llbc in\ndef moved.frame : St := {lean_term(st([L(['v_bot', I('u32', 5), 'v_bot'])]))}\n")
    out.append("end LambdaHoare.Rust.Images\n")
    return "\n".join(out)


def run_lean():
    out = [HEADER, "import Images\n", "/-! `#lh_rs_run` on every image, against the outcome the Rust source has under\n"
           "rustc with overflow checks. Not refuted is not correct: these are runs of the program under our\n"
           "semantics. -/\n", "namespace LambdaHoare.Rust.Images\n"]
    verifies = {
        "incr_max": "rs-semantics#Machine integers#Unsigned overflow panics",
        "div_min_neg1": "rs-semantics#Machine integers#Signed division overflow panics",
        "sh_1_32": "rs-semantics#Machine integers#Oversized shift and negated minimum panic",
        "wrap_rv": "rs-semantics#Machine integers#Wrapping add does not fault",
        "bump": "rs-semantics#Loans and borrows#Mutable borrow round trip",
        "unbox": "rs-semantics#Loans and borrows#Box is owned in place",
        "get_oob": "rs-semantics#Panics and stuck states are faults#Out-of-bounds index is a bounds fault",
        "moved": "rs-semantics#Panics and stuck states are faults#Reading a moved value is stuck, not undefined",
        "push2": "rs-semantics#Opaque calls read a trace#Vec::push through the trace",
        "is_empty": "rs-semantics#Argument views of opaque calls#A shared argument shows its value",
        "push2_pop": "rs-semantics#Opaque calls read a trace#Unanswered call is an environment outcome",
        "len3": "rs-semantics#Structural core builtins#Slice length is a builtin",
        "w_100": "rs-semantics#Structural core builtins#wrapping_add is a builtin",
        "sum_slice": "rs-conformance#Interpreter over the signature#Run a loop over a slice",
        "spin": "rs-conformance#Interpreter over the signature#Fuel runs out",
    }
    for nm, im in IMAGES.items():
        fn = im["fns"][0][0]
        if nm in verifies:
            out.append(f"-- @tg: verifies:: [[openspec:{verifies[nm]}]]")
        if im["expect"] is None:
            msg = ("out of fuel after 1000 steps (domain: 1 input, fuel 1000); this is not a claim of divergence or "
                   "safety")
            out.append(f"/-- info: {msg} -/\n#guard_msgs in #lh_rs_run {nm} {fn} [] (fuel := 1000)\n")
        else:
            out.append(f"/-- info: {im['expect']} -/\n#guard_msgs in #lh_rs_run {nm} {fn}\n")
    out.append("end LambdaHoare.Rust.Images\n")
    return "\n".join(out)


CERTIFIED = {  # theorem name -> (image, outcome pattern written in the signature's syntax)
    "get_oob_run": ("get_oob", "(co_fault (f_panic fk_bounds))"),
    "get_in_run": ("get_in", None),
    "goz_some7_run": ("goz_some7", None),
    "incr_max_run": ("incr_max", "(co_fault (f_panic fk_overflow))"),
    "bump_run": ("bump", None),
    "push2_run": ("push2", None),
    "push2_panic_run": ("push2_panic", "(co_fault (f_panic fk_explicit))"),
    "moved_run": ("moved", "(co_fault f_stuck)"),
}


def certified_lean():
    out = [HEADER, "import LambdaHoareRust\n",
           "/-! Certified runs: `lf_certify` turns an ELPI run over `rust/elpi/lh_rs_sig.elpi` into a term of the\n"
           "exported `Llbc` inductive types, checked by Lean's kernel. -/\n",
           "-- @tg: implements:: [[openspec:rs-conformance#Certified runs]]",
           'lf_signature LambdaHoare.Rust.Llbc "../elpi/lh_rs_sig.elpi"\n', "namespace LambdaHoare.Rust\n"]
    for thm, (nm, outcome) in CERTIFIED.items():
        im = IMAGES[nm]
        out.append(f"-- `{im['src']}`: run of image `{nm}`.")
        if thm == "get_oob_run":
            out.append("-- @tg: verifies:: [[openspec:rs-conformance#Certified runs#Certified panic of get]]")
        if thm == "goz_some7_run":
            out.append("-- @tg: verifies:: [[openspec:rs-conformance#Certified runs#Certified return of a match on an enum]]")
        out.append(f"lf_certify LambdaHoare.Rust.Llbc {thm} lp%{{ fncall {im['table']} z {im['args']} {im['entry']} "
                   f"{outcome or 'C'} }}%\n")
    # the state after `let r = &mut a` in bump: a holds the loan, r the borrow
    pre = seq(*BUMP_PREFIX)
    frame = L(["v_bot", "v_bot", "v_bot"])
    after = L(["v_bot", "(v_mloan z)", f"(v_mborrow z {I('u32', 1)})"])
    out.append("-- `bump`, after `let r = &mut a`: `a` holds loan 0 and `r` the borrow of `1`.")
    out.append("-- @tg: verifies:: [[openspec:rs-semantics#Loans and borrows#Mutable borrow round trip]]")
    out.append(f"lf_certify LambdaHoare.Rust.Llbc bump_borrow lp%{{ exec ft_nil {pre} {st([frame])} "
               f"(o_ok {st([after], 1)}) }}%\n")
    out.append("-- The body of `moved` from its entry frame.")
    out.append(f"lf_certify LambdaHoare.Rust.Llbc moved_body lp%{{ exec ft_nil {mvcp} "
               f"{st([L(['v_bot', I('u32', 5), 'v_bot'])])} (o_fault f_stuck) }}%\n")
    out.append("end LambdaHoare.Rust\n")
    return "\n".join(out)


def main():
    root = Path(__file__).resolve().parent.parent / "rust" / "tests"
    files = {root / "Images.lean": images_lean(), root / "RunTests.lean": run_lean(),
             root / "Certified.lean": certified_lean()}
    stale = [p for p, s in files.items() if not p.exists() or p.read_text() != s]
    if "--check" in sys.argv:
        for p in stale:
            print(f"stale: {p} (run python3 -I scripts/gen-rs-images.py)")
        sys.exit(1 if stale else 0)
    for p, s in files.items():
        p.write_text(s)
        print(f"wrote {p.relative_to(root.parent.parent)}")


if __name__ == "__main__":
    main()
