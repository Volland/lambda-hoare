import Certified
import Images

/-! Theorems over `Statement.lean` from certified runs. Each is about the image under our semantics
(conformance-tested against rustc and Miri), not about the Rust source; not refuted is not correct. -/

namespace LambdaHoare.Rust
open LambdaHoare.Rust.Llbc

/-- A statement with a faulting run is not `Safe`, whatever the postcondition. -/
theorem not_safe_of_fault {F : Fntable} {s : Stmt} {st : St} {Q : Outcome → Prop} {f : Fault}
    (h : Exec F s st (.o_fault f)) : ¬ Safe F s st Q := by
  intro hs
  rcases hs _ h with h' | ⟨_, h'⟩
  · cases h'
  · exact h' f rfl

-- @tg: verifies:: [[openspec:rs-semantics#Statement file#Safe is not vacuous for a stuck image]]
/-- Moving local 1 and then copying it is stuck, so the body is not `Safe`, even for `True`. -/
theorem moved_not_safe : ¬ Safe .ft_nil Images.moved.body Images.moved.frame (fun _ => True) :=
  not_safe_of_fault moved_body

/-- The value `n` as a `w`-bit little-endian bit string. -/
def bitsN : Nat → Nat → Bits
  | 0, _ => .bnil
  | w + 1, n => .bc (if n % 2 = 1 then .k1 else .k0) (bitsN w (n / 2))

/-- `n : u32`. -/
def u32 (n : Nat) : Val := .v_int .u32 (bitsN 32 n)

/-- The test contract of `Vec::<u32>::push` (function 1): no precondition; it returns `()`
without panicking and its `&mut` argument then holds the vector with the pushed value appended.
A hypothesis, written for this test; not a model of `std`. -/
def vecPushExt : ExtContract
  | .s .z => some
    { pre := fun _ => True
      post := fun args r outs => ∀ xs x, args = vlist [.v_mborrow (num 1) (.v_array (vlist xs)), x] →
        r = .r_val (.v_adt .z .v_nil) ∧ outs = vlist [.v_array (vlist (xs ++ [x]))] }
  | _ => none

/-- `push2`'s specification: called on a `&mut` to a vector, it leaves `2` appended to it. -/
def push2Spec : Spec where
  pre args := ∃ xs, args = [.mut (.v_array (vlist xs))]
  post args _ finals := ∀ xs, args = [.mut (.v_array (vlist xs))] →
    finals = [some (.v_array (vlist (xs ++ [u32 2])))]

/-- The trace of a state. -/
def traceOf : St → Trace
  | .st_mk _ _ tr => tr

-- @tg: verifies:: [[openspec:rs-semantics#Safe, TraceOk and FnHolds#A panicking answer breaks FnHolds]]
/-- Without a contract for `vec_push`, a trace may answer it with a panic, and `push2` then
panics: `FnHolds` fails. -/
theorem push2_not_holds_without_contract : ¬ FnHolds (fun _ => none) Images.push2_panic.table (num 0) push2Spec := by
  intro h
  have htr : TraceOk (fun _ => none) (traceOf Images.push2_panic.entry) := by
    simp [traceOf, Images.push2_panic.entry, TraceOk]
  have hc := h [.mut (.v_array (vlist [u32 1]))] _ ⟨[u32 1], rfl⟩ htr _ push2_panic_run
  rcases hc with hc | ⟨_, _, hc, _⟩ <;> cases hc

end LambdaHoare.Rust
