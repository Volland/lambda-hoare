import LambdaHoareRust.Proof.Div

/-!
Shifts, masks, casts, disjoint `or` and unsigned products in terms of `Bits.toNat` (R4): what `rs_arith` uses for
`&`, `|`, `<<`, `>>` and `as`. Untrusted, proved over the export.
-/

namespace LambdaHoare.Rust.Llbc

/-- `&` with a mask of `k` low ones is the remainder by `2 ^ k`. -/
theorem Andb.mask {a m r : Bits} (h : Andb a m r) :
    ∀ k, m.toNat + 1 = 2 ^ k → r.len = a.len ∧ r.toNat = a.toNat % 2 ^ k := by
  induction h with
  | andb_nil => intro k _; simp
  | @andb_cons x a y m z r _ hb ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Bits.toNat_bc, Nat.pow_zero] at hk
      obtain ⟨h1, h2⟩ := ih 0 (by simp; omega)
      have : y = .k0 := by cases y <;> simp_all
      subst this
      simp only [Nat.pow_zero, Nat.mod_one] at h2 ⊢
      cases hb <;> simp [h1, h2]
    | succ k =>
      have hp := Nat.two_pow_pos k
      simp only [Bits.toNat_bc, Nat.pow_succ] at hk
      have hy : y = .k1 := by cases y <;> simp at hk ⊢; omega
      subst hy
      obtain ⟨h1, h2⟩ := ih k (by simp at hk; omega)
      refine ⟨by simp [h1], ?_⟩
      have key : (2 * a.toNat + x.val) % (2 ^ k * 2) = 2 * (a.toNat % 2 ^ k) + x.val := by
        rw [Nat.mul_comm (2 ^ k), Nat.mod_mul]
        have := x.val_le
        rw [show (2 * a.toNat + x.val) % 2 = x.val by omega, show (2 * a.toNat + x.val) / 2 = a.toNat by omega]
        omega
      rw [Bits.toNat_bc, Bits.toNat_bc, Nat.pow_succ, key, h2]
      cases hb <;> simp

/-- `|` of a multiple of `2 ^ k` with a value below `2 ^ k` is their sum. -/
theorem Orb.add {a b r : Bits} (h : Orb a b r) :
    ∀ k, a.toNat % 2 ^ k = 0 → b.toNat < 2 ^ k → r.len = a.len ∧ r.toNat = a.toNat + b.toNat := by
  induction h with
  | orb_nil => intro k _ _; simp
  | @orb_cons x a y b z r _ hb ih =>
    intro k h1 h2
    cases k with
    | zero =>
      simp only [Bits.toNat_bc, Nat.pow_zero] at h2
      obtain ⟨g1, g2⟩ := ih 0 (by simp [Nat.mod_one]) (by simp; omega)
      have : y = .k0 := by cases y <;> simp_all
      subst this
      refine ⟨by simp [g1], ?_⟩
      cases hb <;> simp [g2] <;> omega
    | succ k =>
      simp only [Bits.toNat_bc, Nat.pow_succ, Nat.mul_comm (2 ^ k)] at h1 h2
      rw [Nat.mod_mul] at h1
      have hx : x = .k0 := by cases x <;> simp at h1 ⊢
      subst hx
      obtain ⟨g1, g2⟩ := ih k (by simp at h1; omega) (by have := y.val_le; omega)
      refine ⟨by simp [g1], ?_⟩
      cases hb <;> simp [g2] <;> omega

theorem Shr1.spec {a r : Bits} (h : Shr1 .k0 a r) : r.len = a.len ∧ r.toNat = a.toNat / 2 := by
  cases h; rename_i x _ hs
  obtain ⟨s1, s2⟩ := hs.spec
  have := x.val_le
  exact ⟨by simp [s1], by rw [s2, Bits.toNat_bc]; simp; omega⟩

/-- `>>` on an unsigned value divides by `2 ^ n`. -/
theorem Shrn.spec {n : Num} {a r : Bits} (h : Shrn .k0 n a r) :
    r.len = a.len ∧ r.toNat = a.toNat / 2 ^ n.toNat := by
  generalize he : Bit.k0 = e at h
  induction h with
  | shrn_z => simp [Num.toNat]
  | shrn_s _ h1 ih =>
    subst he
    obtain ⟨g1, g2⟩ := ih
    obtain ⟨s1, s2⟩ := h1.spec
    refine ⟨g1.trans s1, ?_⟩
    rw [g2, s2, Num.toNat, Nat.pow_succ, Nat.mul_comm (2 ^ _), ← Nat.div_div_eq_div_mul]

theorem Shl1.spec {a r : Bits} {l : Bit} (h : Shl1 a r l) :
    r.len = a.len ∧ r.toNat = 2 * a.toNat % 2 ^ a.len := by
  cases h; rename_i i hs
  obtain ⟨s1, s2⟩ := hs.spec
  refine ⟨by simp [s1], ?_⟩
  have := i.toNat_lt
  rw [s2, s1, Bits.toNat_bc, Bit.val_k0, Nat.add_zero, Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc,
    Nat.mul_comm 2 (2 ^ i.len), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- `<<` multiplies by `2 ^ n`, modulo the width. -/
theorem Shln.spec {n : Num} {a r : Bits} (h : Shln n a r) :
    r.len = a.len ∧ r.toNat = a.toNat * 2 ^ n.toNat % 2 ^ a.len := by
  induction h with
  | shln_z => rename_i a; simp [Num.toNat, Nat.mod_eq_of_lt a.toNat_lt]
  | shln_s _ h1 ih =>
    obtain ⟨g1, g2⟩ := ih
    obtain ⟨s1, s2⟩ := h1.spec
    refine ⟨g1.trans s1, ?_⟩
    rw [g2, s2, s1, Nat.mod_mul_mod, Num.toNat, Nat.pow_succ]
    congr 1; ac_rfl

/-- An unsigned cast keeps the low bits. -/
theorem Resize.spec {e : Bit} {b r : Bits} {w : Num} (h : Resize e b w r) (he : e = .k0) :
    r.len = w.toNat ∧ r.toNat = b.toNat % 2 ^ w.toNat := by
  induction h with
  | resize_z => simp [Num.toNat, Nat.mod_one]
  | resize_bit _ ih =>
    obtain ⟨g1, g2⟩ := ih
    rename_i x b w r _
    refine ⟨by simp [g1, Num.toNat], ?_⟩
    rw [Bits.toNat_bc, Bits.toNat_bc, g2, Num.toNat, Nat.pow_succ, Nat.mul_comm (2 ^ _), Nat.mod_mul]
    have := x.val_le
    rw [show (2 * b.toNat + x.val) % 2 = x.val by omega, show (2 * b.toNat + x.val) / 2 = b.toNat by omega]
    omega
  | resize_ext _ ih =>
    obtain ⟨g1, g2⟩ := ih
    subst he
    exact ⟨by simp [g1, Num.toNat], by simp at g2; simp [g2]⟩

/-- One partial product of a shift-and-add multiplication, modulo `P`. -/
theorem mul_step {A X B A1 C P : Nat} (h : A1 + P * C = A + X) :
    (A1 + 2 * X % P * B) % P = (A + X * (2 * B + 1)) % P := by
  rw [Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod, ← Nat.add_mul_mod_self_left _ P C]
  congr 1
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm X 2 B, Nat.mul_assoc]
  omega

theorem Umul_acc.spec {acc x b r : Bits} {o f : Bit} (h : Umul_acc acc x o b r f) :
    x.len = acc.len → r.len = acc.len ∧ r.toNat = (acc.toNat + x.toNat * b.toNat) % 2 ^ acc.len := by
  induction h with
  | umul_acc_nil => intro _; simp [Nat.mod_eq_of_lt (Bits.toNat_lt _)]
  | umul_acc_0 _ _ h1 ih =>
    intro hl
    obtain ⟨s1, s2⟩ := h1.spec
    obtain ⟨g1, g2⟩ := ih (s1.trans hl)
    refine ⟨g1, ?_⟩
    rw [g2, s2, hl, Bits.toNat_bc, Bit.val_k0, Nat.add_zero, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    congr 2; rw [Nat.mul_comm 2, Nat.mul_assoc]
  | umul_acc_1 _ _ _ h1 _ ha ih =>
    intro hl
    obtain ⟨s1, s2⟩ := h1.spec
    obtain ⟨a1, a2, a3⟩ := ha.spec
    obtain ⟨g1, g2⟩ := ih (by rw [s1, a2, hl])
    refine ⟨g1.trans a2, ?_⟩
    rw [g2, s2, a2, hl, Bits.toNat_bc, Bit.val_k1]
    exact mul_step (by simpa using a3)

/-- The unsigned product, modulo `2 ^ w`. -/
theorem Umul.spec {a b r : Bits} {f : Bit} (h : Umul a b r f) :
    r.len = a.len ∧ r.toNat = a.toNat * b.toNat % 2 ^ a.len := by
  cases h with | umul_def h hz =>
  obtain ⟨z1, z2⟩ := hz.spec
  obtain ⟨g1, g2⟩ := h.spec z1.symm
  exact ⟨g1.trans z1, by rw [g2, z1, z2, Nat.zero_add]⟩

/-- `r` is what a wrapping operation returns, whether it wrapped or not. -/
def Ares.Is (o : Ares) (r : Bits) : Prop := o = .ar_ok r ∨ o = .ar_ovf r

/-- Under wrapping arithmetic the overflow flag does not matter: one case, not two. -/
theorem Ovm.wrap {a : Ares} {t : Ity} {o : Bres} (h : Ovm .om_wrap a t o) :
    ∃ r, o = .br_ok (.v_int t r) ∧ a.Is r := by
  cases h
  · exact ⟨_, rfl, Or.inl rfl⟩
  · exact ⟨_, rfl, Or.inr rfl⟩

theorem Imul.wrap {a b r : Bits} {o : Ares} (h : Imul .sg_u a b o) (hr : o.Is r) :
    r.len = a.len ∧ r.toNat = a.toNat * b.toNat % 2 ^ a.len := by
  cases h with | imul_u hm hu =>
  cases hm <;> rcases hr with hr | hr <;> cases hr <;> exact hu.spec

theorem Iadd.wrap {a b r : Bits} {o : Ares} (h : Iadd .sg_u a b o) (hr : o.Is r) :
    r.len = a.len ∧ b.len = a.len ∧ r.toNat = (a.toNat + b.toNat) % 2 ^ a.len := by
  have key : ∀ f, Aflag o r f → r.len = a.len ∧ b.len = a.len ∧
      r.toNat = (a.toNat + b.toNat) % 2 ^ a.len := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := iadd_u h hf
    refine ⟨h2.trans h1.symm, h1.symm, ?_⟩
    rw [h1, ← h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h2 ▸ r.toNat_lt)]
  rcases hr with rfl | rfl
  · exact key _ .aflag_ok
  · exact key _ .aflag_ovf

theorem Isub.wrap {a b r : Bits} {o : Ares} (h : Isub .sg_u a b o) (hr : o.Is r) :
    r.len = a.len ∧ b.len = a.len ∧ r.toNat = (a.toNat + (2 ^ a.len - b.toNat)) % 2 ^ a.len := by
  cases h with | @isub_u _ _ _ NB R C F hm hb ha hn =>
  obtain ⟨n1, n2⟩ := hn.spec
  obtain ⟨a1, a2, a3⟩ := ha.spec
  have hl : b.len = a.len := n1.symm.trans a1
  rw [hl] at n2
  have e : a.toNat + (2 ^ a.len - b.toNat) = R.toNat + 2 ^ a.len * C.val := by
    rw [a3, Bit.val_k1]; omega
  have key : R.len = a.len ∧ b.len = a.len ∧
      R.toNat = (a.toNat + (2 ^ a.len - b.toNat)) % 2 ^ a.len := by
    refine ⟨a2, hl, ?_⟩
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a2 ▸ R.toNat_lt)]
  cases hm <;> rcases hr with hr | hr <;> cases hr <;> exact key

end LambdaHoare.Rust.Llbc
