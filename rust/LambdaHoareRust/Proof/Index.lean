import LambdaHoareRust.Proof.Arith
import LambdaHoareRust.EqFacts

/-!
Indexing a slice at a symbolic index: what `Vatb` (the read of element `B` of a list value) means
as numbers, so the proof layer reads `es[i]` without unrolling the bit-level decrement.
Untrusted, proved over the export.
-/

namespace LambdaHoare.Rust.Llbc

theorem Iszero.spec {b : Bits} (h : Iszero b) : b.toNat = 0 := by
  induction h with
  | iszero_nil => rfl
  | iszero_cons _ ih => simp [ih, Bit.val]

theorem Nonzero.spec {b : Bits} (h : Nonzero b) : 0 < b.toNat := by
  induction h with
  | nonzero_here => simp [Bit.val]
  | nonzero_later _ ih => simp [Bit.val]; omega

theorem Olike.spec {a o : Bits} (h : Olike a o) : o.len = a.len ∧ o.toNat + 1 = 2 ^ a.len := by
  induction h with
  | olike_nil => simp
  | olike_cons _ ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp [h1], ?_⟩
    simp only [Bits.toNat_bc, Bits.len_bc, Bit.val_k1, Nat.pow_succ]
    omega

/-- The decrement of a positive number. -/
theorem Bdec.spec {b r : Bits} (h : Bdec b r) (hb : 0 < b.toNat) :
    r.len = b.len ∧ r.toNat = b.toNat - 1 := by
  cases h with
  | @bdec_def _ C ha ho =>
    obtain ⟨hol, hov⟩ := ho.spec
    obtain ⟨_, hrl, hs⟩ := ha.spec
    refine ⟨hrl, ?_⟩
    have hr := Bits.toNat_lt r
    rw [hrl] at hr
    cases C <;> simp only [Bit.val_k0, Bit.val_k1] at hs <;> omega

/-- Element `n` of a list typed `AllTy t` has type `t`. -/
theorem Val.AllTy.nth {es w : Val} {t : Ty} {n : Nat} (hty : es.AllTy t) (h : es.nth n = some w) :
    w.HasTy t := by
  induction es generalizing n with
  | v_cons v vs _ ih =>
    simp only [Val.AllTy] at hty
    cases n with
    | zero => simp only [Val.nth, Option.some.injEq] at h; exact h ▸ hty.1
    | succ n => simp only [Val.nth] at h; exact ih hty.2 h
  | _ => simp [Val.nth] at h

/-- Reading element `B` of a list of integers: in bounds, the element, and the read succeeds;
out of bounds, the read is stuck. -/
theorem Vatb.typed {es w : Val} {B : Bits} {st : Vst} {t : Ity}
    (hty : es.AllTy (.int t)) (h : Vatb es B .rp_nil w st) :
    (B.toNat < es.len → st = .vs_ok ∧ es.nth B.toNat = some w) ∧
      (es.len ≤ B.toNat → st = .vs_stuck) := by
  induction es generalizing B w st with
  | v_cons H T _ ih =>
    simp only [Val.AllTy] at hty
    cases h with
    | vatb_here hv hz =>
      have h0 := hz.spec
      cases hv with
      | vat_nil_mloan => simp [Val.HasTy] at hty
      | vat_nil => exact ⟨fun _ => ⟨rfl, by simp [h0, Val.nth]⟩, fun h => by simp [Val.len] at h; omega⟩
    | @vatb_later _ _ _ _ _ _ B1 hT hd hnz =>
      have hp := hnz.spec
      obtain ⟨_, hd⟩ := hd.spec hp
      obtain ⟨i1, i2⟩ := ih hty.2 hT
      have hB : B.toNat = B1.toNat + 1 := by omega
      refine ⟨fun hl => ?_, fun hl => i2 (by simp [Val.len] at hl; omega)⟩
      obtain ⟨hs, hn⟩ := i1 (by simp [Val.len] at hl; omega)
      exact ⟨hs, by rw [hB, Val.nth]; exact hn⟩
    | vatb_bad ho hk => cases hk; exact ho.not_left.elim
  | v_nil =>
    cases h with
    | vatb_nil => exact ⟨fun h => by simp [Val.len] at h, fun _ => rfl⟩
    | vatb_bad ho hk => cases hk; exact ho.not_right.elim
  | _ => simp [Val.AllTy] at hty

end LambdaHoare.Rust.Llbc
