import LambdaHoareRust.Proof.Plan
import s5_conformance.Image.sum_slice
import s5_conformance.Spec.sum_slice
import sum_slice

/-!
Rust functions with loops, proved against their generated specs by `lh_rs_wp` with the loop
invariants of their certificates (`rust/certs/`). Each theorem is about the program under our
semantics (conformance-tested against rustc and Miri), not about rustc's output.
-/

open LambdaHoare.Rust LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof

namespace LambdaHoare.Rust.Out.s5_conformance

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

-- @tg: verifies:: [[openspec:rs-proof#Rust certificates#Certificate of sum_slice has one invariant]]
/-- `sum_slice` meets its spec: it returns the sum of the slice's elements, and the addition never
overflows when the slice has fewer than 1000 elements, each below 1000. The loop is proved with the
one invariant of `sum_slice.cert`. -/
theorem sum_slice_holds :
    FnHolds (fun _ => none) sum_slice.table sum_slice.id sum_slice.spec := by
  lh_rs_wp cert := sum_slice.cert

end LambdaHoare.Rust.Out.s5_conformance
