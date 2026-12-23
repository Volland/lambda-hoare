import LambdaHoareRust.Proof.Plan
import s5_conformance.Image.max_index
import s5_conformance.Spec.max_index
import max_index

/-! One slow proof of `Proof/Loops.lean`, in its own module so that Lake builds them in parallel. -/

open LambdaHoare.Rust LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof

namespace LambdaHoare.Rust.Out.s5_conformance

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

-- about twice `sum_slice`'s work: two element reads and a signed comparison per iteration
-- @tg: verifies:: [[openspec:rs-proof#Certificate search#Second candidate invariant succeeds]]
/-- info: lh_rs_wp: candidate 1 succeeded (2 tried; depth budget 64, time 3600 s)
  candidate 0 fails at rule Wp.assert, a premise not closed (see rust/docs/proof.md#assert): outcome Outcome.o_fault (Fault.f_panic FaultKind.fk_bounds) -/
#guard_msgs (info, substring := true) in
set_option maxHeartbeats 80000000 in
/-- `max_index` meets its spec: for a nonempty slice of `i32`, it returns an index in bounds whose
element is at least every element (signed), the first included. The loop is proved by certificate
search: `max_index.weak` fails, then the one invariant of `max_index.cert` succeeds (`m < i ≤ len`
and `xs[m]` a largest of the first `i` elements). -/
theorem max_index_holds :
    FnHolds (fun _ => none) max_index.table max_index.id max_index.spec := by
  lh_rs_wp candidates := max_index.candidates

end LambdaHoare.Rust.Out.s5_conformance
