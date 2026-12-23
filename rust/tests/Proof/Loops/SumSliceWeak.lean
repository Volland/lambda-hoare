import LambdaHoareRust.Proof.Plan
import s5_conformance.Image.sum_slice
import s5_conformance.Spec.sum_slice
import sum_slice

/-! One slow proof of `Proof/Loops.lean`, in its own module so that Lake builds them in parallel. -/

open LambdaHoare.Rust LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof

namespace LambdaHoare.Rust.Out.s5_conformance

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

-- @tg: verifies:: [[openspec:rs-proof#Certificate search#No candidate works]]
/-- error: lh_rs_wp: no candidate certificate succeeded (1 of 1 tried; depth budget 64, time 3600 s); this is not a claim that the function is incorrect:
  candidate 0 fails at rule Wp.assert, a premise not closed (see rust/docs/proof.md#assert): outcome Outcome.o_fault (Fault.f_panic FaultKind.fk_overflow) -/
#guard_msgs (error, substring := true) in
example : FnHolds (fun _ => none) sum_slice.table sum_slice.id sum_slice.spec := by
  lh_rs_wp candidates := [(2, [sum_slice.weak])]

end LambdaHoare.Rust.Out.s5_conformance
