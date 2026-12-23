import LambdaHoareRust.Proof.Plan
import s5_conformance.Image.incr
import s5_conformance.Spec.incr

/-!
Opaque calls through their contracts, and the failures `lh_rs_wp` reports. A failure is never a
claim that the function is incorrect; a theorem is about the program under our semantics
(conformance-tested against rustc and Miri), not about rustc's output.

`callG` is `fn f(x: u32) -> u32 { g(x) }` with `g` opaque (function 1), written by hand as an
image. The contracts are hypotheses of these tests, never axioms.
-/

namespace LambdaHoare.Rust.Proof.Errors
open LambdaHoare.Rust LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `n : u32`. -/
def u32 (n : Nat) : Val := .v_int .u32 (bitsN 32 n)

/-- `fn f(x: u32) -> u32 { g(x) }`; `g` (function 1) is opaque. -/
def callG : Fntable :=
  .ft_body .z (.s (.s .z))
    (.s_seq (.s_call (.s .z) (.ops_cons (.op_copy (.pl_local (.s .z))) .ops_nil) (.pl_local .z)) .s_return)
    (.ft_opaque (.s .z) .ft_nil)

/-- `f` returns 7. -/
def callGSpec : Spec where
  pre args := ArgsTy args [.val (.int .u32)] ∧ True
  post _ r _ := r = u32 7

/-- `g` always returns 7. -/
def g7 : ExtContract
  | .s .z => some { pre := fun _ => True, post := fun _ r _ => r = .r_val (u32 7) }
  | _ => none

/-- `g` returns 7, or panics. -/
def g7p : ExtContract
  | .s .z => some { pre := fun _ => True, post := fun _ r _ => r = .r_panic ∨ r = .r_val (u32 7) }
  | _ => none

/-- Through `g`'s contract, `f` returns 7: the trace's answer meets the contract (`TraceOk`). -/
theorem callG_holds : FnHolds g7 callG (num 0) callGSpec := by lh_rs_wp

-- @tg: verifies:: [[openspec:rs-proof#Opaque-call rule#No contract, no rule]]
/-- error: lh_rs_wp: no contract in ext for opaque function 1 -/
#guard_msgs (error, substring := true) in
example : FnHolds (fun _ => none) callG (num 0) callGSpec := by lh_rs_wp

-- @tg: verifies:: [[openspec:rs-proof#Opaque-call rule#A contract that admits panics blocks the proof]]
/-- at: rule Wp.call_rel, a premise not closed (see rust/docs/proof.md#call_rel)
  outcome: Outcome.o_fault (Fault.f_panic FaultKind.fk_explicit) -/
#guard_msgs (error, substring := true) in
example : FnHolds g7p callG (num 0) callGSpec := by lh_rs_wp

open Out.s5_conformance in
-- @tg: verifies:: [[openspec:rs-proof#lh_rs_wp tactic#Overflow is not provable away]]
/-- at: rule Wp.assert, a premise not closed (see rust/docs/proof.md#assert)
  outcome: Outcome.o_fault (Fault.f_panic FaultKind.fk_overflow) -/
#guard_msgs (error, substring := true) in
example : FnHolds (fun _ => none) incr.table incr.id
    { incr.spec with pre := fun args => ArgsTy args [.mut (.int .u32)] ∧ True } := by lh_rs_wp

end LambdaHoare.Rust.Proof.Errors
