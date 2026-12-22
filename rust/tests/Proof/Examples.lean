import LambdaHoareRust.Proof.Plan
import s5_conformance.Image.incr
import s5_conformance.Spec.incr
import s5_conformance.Image.get_or_zero
import s5_conformance.Spec.get_or_zero
import s5_conformance.Image.mid
import s5_conformance.Spec.mid
import s5_conformance.Image.get
import s5_conformance.Spec.get

/-!
Rust functions of `examples/s5` proved against their generated specs by `lh_rs_wp`: the ELPI
planner picks the rule for each statement, Lean applies them and closes the side conditions.
Each theorem is about the program under our semantics (conformance-tested against rustc and Miri),
not about rustc's output.
-/

open LambdaHoare.Rust LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof

namespace LambdaHoare.Rust.Out.s5_conformance

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

-- @tg: verifies:: [[openspec:rs-proof#lh_rs_wp tactic#incr is proved]]
/-- `incr` meets its spec: `x < u32::MAX` gives `x + 1`, and it never overflows. -/
theorem incr_holds : FnHolds (fun _ => none) incr.table incr.id incr.spec := by
  lh_rs_wp

/-- `get_or_zero` meets its spec: `Some x` gives `x`, `None` gives `0`; the `s_ub` default arm is
unreachable. -/
theorem get_or_zero_holds :
    FnHolds (fun _ => none) get_or_zero.table get_or_zero.id get_or_zero.spec := by
  lh_rs_wp

/-- `mid` meets its spec: for `lo ≤ hi` it returns `lo + (hi - lo) / 2` and never overflows; the
division's stuck and divide-by-zero branches are refuted, since the divisor is the constant 2. -/
theorem mid_holds : FnHolds (fun _ => none) mid.table mid.id mid.spec := by
  lh_rs_wp

/-- `get` meets its spec: for `i < xs.len()` it returns `xs[i]`; the bounds check's panic is
refuted by the precondition, with the slice shorter than `2^63` (its type, `Val.HasTy`), so the
length's conversion to `usize` does not wrap. -/
theorem get_holds : FnHolds (fun _ => none) get.table get.id get.spec := by
  lh_rs_wp

end LambdaHoare.Rust.Out.s5_conformance
