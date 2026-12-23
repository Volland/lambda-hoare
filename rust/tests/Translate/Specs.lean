import s5_conformance.Spec.get
import s5_conformance.Spec.incr
import s5_conformance.Spec.get_or_zero

/-! What R2's generated contracts (`rust/out/s5_conformance/Spec/`) mean, stated by hand and proved:
each generated `Spec` is a `match` (so that `decide` evaluates it in spec conformance), and these
theorems give its meaning in the form the rs-contracts scenarios state. -/

namespace LambdaHoare.Rust.Out.s5_conformance
open LambdaHoare.Rust LambdaHoare.Rust.Llbc

-- @tg: verifies:: [[openspec:rs-contracts#Spec translation to Spec#Spec of get]]
-- @tg: verifies:: [[openspec:rs-contracts#Preconditions carry the argument types#Typed precondition of get]]
theorem get_pre_iff (args : List Arg) :
    get.spec.pre args ↔ ∃ es i, args = [.shr (.v_array es), .val (.v_int .usize i)] ∧
      es.AllTy (.int .u32) ∧ es.len < 2 ^ 63 ∧ i.len = 64 ∧ i.toNat < es.len := by
  constructor
  · rintro ⟨hty, h⟩
    match args, hty, h with
    | [.shr (.v_array es), .val (.v_int .usize i)], hty, h =>
      simp only [ArgsTy, Val.HasTy, Ity.width, true_and, and_true] at hty
      exact ⟨es, i, rfl, hty.1.1, hty.1.2, hty.2, by simpa using h⟩
  · rintro ⟨es, i, rfl, he, hl, hi, h⟩
    exact ⟨by simp [ArgsTy, Val.HasTy, Ity.width, he, hl, hi], by simpa using h⟩

-- @tg: verifies:: [[openspec:rs-contracts#Spec translation to Spec#old and the exit view of a mutable borrow]]
theorem incr_post_iff (a b : Bits) (r : Val) :
    incr.spec.post [.mut (.v_int .u32 a)] r [some (.v_int .u32 b)] ↔ b.toNat = a.toNat + 1 := by
  show decide ((Int.ofNat b.toNat) = (Int.ofNat a.toNat) + (1 : Int)) = true ↔ _
  simp only [decide_eq_true_eq, Int.ofNat_eq_natCast]
  constructor <;> intro h <;> omega

-- @tg: verifies:: [[openspec:rs-contracts#Lean escape hatch#Raw Lean postcondition]]
theorem get_or_zero_none (o r : Val) (h : get_or_zero.spec.post [.val o] r List.nil)
    (ho : o = .v_adt .z .v_nil) : r = .v_int .u32 (bitsN 32 0) := h ho

end LambdaHoare.Rust.Out.s5_conformance
