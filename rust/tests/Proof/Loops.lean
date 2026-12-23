import Proof.Loops.SumSlice
import Proof.Loops.SumSliceWeak
import Proof.Loops.MaxIndex

/-!
Rust functions with loops, proved against their generated specs by `lh_rs_wp` with the loop
invariants of their certificates (`rust/certs/`). Each theorem is about the program under our
semantics (conformance-tested against rustc and Miri), not about rustc's output.
-/
