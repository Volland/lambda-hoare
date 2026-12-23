import LambdaHoareRust.Proof.Index

/-!
Unsigned subtraction and division as numbers: what `Isub .sg_u` and `Udiv` (restoring long
division, one level per bit) compute, so the proof layer never unrolls them on symbolic bits.
Untrusted, proved over the export.
-/

namespace LambdaHoare.Rust.Llbc

theorem Notb.spec {a b : Bits} (h : Notb a b) : b.len = a.len ∧ a.toNat + b.toNat + 1 = 2 ^ a.len := by
  induction h with
  | notb_nil => simp
  | notb_cons _ hn ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp [h1], ?_⟩
    simp only [Bits.toNat_bc, Bits.len_bc, Nat.pow_succ]
    cases hn <;> simp only [Bit.val_k0, Bit.val_k1] <;> omega

theorem Snoc.spec {a r : Bits} {k : Bit} (h : Snoc a k r) :
    r.len = a.len + 1 ∧ r.toNat = a.toNat + 2 ^ a.len * k.val := by
  induction h with
  | snoc_nil => simp
  | @snoc_cons X A K R _ ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp [h1], ?_⟩
    simp only [Bits.toNat_bc, Bits.len_bc, h2, Nat.pow_succ]
    cases K <;> (try simp only [Bit.val_k0, Bit.val_k1, Nat.mul_zero, Nat.mul_one, Nat.add_zero]) <;> omega

theorem Unsnoc.spec {a i : Bits} {l : Bit} (h : Unsnoc a i l) :
    a.len = i.len + 1 ∧ a.toNat = i.toNat + 2 ^ i.len * l.val := by
  induction h with
  | unsnoc_one => simp
  | @unsnoc_more X Y A I L _ ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp only [Bits.len_bc] at h1 ⊢; omega, ?_⟩
    simp only [Bits.toNat_bc, Bits.len_bc] at h2 ⊢
    rw [h2, Nat.pow_succ]
    cases L <;> (try simp only [Bit.val_k0, Bit.val_k1, Nat.mul_zero, Nat.mul_one, Nat.add_zero]) <;> omega

/-! Signed comparisons: `Cmpi .sg_s` flips the top bits (`Flipmsb`) and compares unsigned, which
orders the two's-complement values (`Bits.toInt`). -/

/-- `toInt` of a cell followed by another: twice the rest, plus the bit. -/
theorem Bits.toInt_bc_bc (x y : Bit) (A : Bits) :
    (Bits.bc x (.bc y A)).toInt = 2 * (Bits.bc y A).toInt + (x.val : Int) := by
  cases x <;> simp [Bits.toInt, Bit.val]

/-- `Unsnoc` on the two's-complement value: the low bits, less the top bit's weight. -/
theorem Unsnoc.toInt {a i : Bits} {m : Bit} (h : Unsnoc a i m) :
    a.toInt = (i.toNat : Int) - 2 ^ i.len * (m.val : Int) := by
  induction h with
  | @unsnoc_one x => cases x <;> simp [Bits.toInt, Bit.val]
  | @unsnoc_more X Y A I L _ ih =>
    rw [Bits.toInt_bc_bc, ih]
    clear ih
    simp only [Bits.toNat_bc, Bits.len_bc, Nat.pow_succ]
    push_cast
    cases X <;> cases L <;> simp only [Bit.val_k0, Bit.val_k1] <;> push_cast <;> omega

/-- Flipping the top bit: the unsigned value is the signed one plus `2^(w-1)`. -/
theorem Flipmsb.spec {a r : Bits} (h : Flipmsb a r) :
    r.len = a.len ∧ (r.toNat : Int) = a.toInt + 2 ^ (a.len - 1) := by
  cases h with
  | flipmsb_def hs hn hu =>
    obtain ⟨u1, -⟩ := hu.spec
    have u3 := hu.toInt
    obtain ⟨s1, s2⟩ := hs.spec
    refine ⟨by omega, ?_⟩
    rw [s2, u3, u1, Nat.add_sub_cancel]
    clear s2 u3
    push_cast
    cases hn <;> simp only [Bit.val_k0, Bit.val_k1] <;> push_cast <;> omega

/-- A signed comparison compares the two's-complement values. -/
theorem Cmpi.s_spec {a b : Bits} {o : Cmp3} (h : Cmpi .sg_s a b o) :
    a.len = b.len ∧ (o = .c3_lt → a.toInt < b.toInt) ∧ (o = .c3_eq → a.toInt = b.toInt) ∧
      (o = .c3_gt → b.toInt < a.toInt) := by
  cases h with
  | cmpi_s hc hb ha =>
    obtain ⟨l, h1, h2, h3⟩ := hc.spec
    obtain ⟨la, ea⟩ := ha.spec
    obtain ⟨lb, eb⟩ := hb.spec
    have hl : a.len = b.len := by omega
    rw [hl] at ea
    refine ⟨hl, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := h1 e; omega
    · have := h2 e; omega
    · have := h3 e; omega

theorem Cmpi.s_lt {a b : Bits} (h : Cmpi .sg_s a b .c3_lt) : a.toInt < b.toInt := h.s_spec.2.1 rfl
theorem Cmpi.s_eq {a b : Bits} (h : Cmpi .sg_s a b .c3_eq) : a.toInt = b.toInt := h.s_spec.2.2.1 rfl
theorem Cmpi.s_gt {a b : Bits} (h : Cmpi .sg_s a b .c3_gt) : b.toInt < a.toInt := h.s_spec.2.2.2 rfl

/-- Unsigned subtraction: `a - b` when it does not go below zero (`ar_ok`). -/
theorem isub_u_ok {a b r : Bits} (h : Isub .sg_u a b (.ar_ok r)) :
    b.len = a.len ∧ r.len = a.len ∧ r.toNat + b.toNat = a.toNat := by
  cases h with
  | @isub_u _ _ _ NB R C F hm hb ha hn =>
    cases hm
    cases hb
    obtain ⟨hnl, hnv⟩ := hn.spec
    obtain ⟨h1, h2, h3⟩ := ha.spec
    refine ⟨by omega, h2, ?_⟩
    simp only [Bit.val_k1] at h3
    have hba : b.len = a.len := hnl ▸ h1
    rw [hba] at hnv
    omega

/-- Unsigned subtraction that went below zero (`ar_ovf`): `a < b`. -/
theorem isub_u_ovf {a b r : Bits} (h : Isub .sg_u a b (.ar_ovf r)) :
    b.len = a.len ∧ a.toNat < b.toNat := by
  cases h with
  | @isub_u _ _ _ NB R C F hm hb ha hn =>
    cases hm
    cases hb
    obtain ⟨hnl, hnv⟩ := hn.spec
    obtain ⟨h1, h2, h3⟩ := ha.spec
    refine ⟨by omega, ?_⟩
    simp only [Bit.val_k0, Bit.val_k1, Nat.mul_zero, Nat.add_zero] at h3
    have hba : b.len = a.len := hnl ▸ h1
    rw [hba] at hnv
    have := Bits.toNat_lt r
    rw [h2] at this
    omega

/-- One step of restoring division: `t` (plus `2 ^ w` when `c` is set) reduced by `b` once if it
can be; `d` says whether it was. -/
theorem Udv_step.spec {c d : Bit} {t b r : Bits} (h : Udv_step c t b d r) (hl : b.len = t.len)
    (hlt : t.toNat + 2 ^ t.len * c.val < 2 * b.toNat) :
    r.len = t.len ∧ r.toNat + d.val * b.toNat = t.toNat + 2 ^ t.len * c.val ∧ r.toNat < b.toNat := by
  cases h with
  | @udv_step_carry _ _ _ NB C ha hn =>
    obtain ⟨hnl, hnv⟩ := hn.spec
    obtain ⟨h1, h2, h3⟩ := ha.spec
    have hr := Bits.toNat_lt r
    rw [h2] at hr
    rw [hl] at hnv
    simp only [Bit.val_k1, Nat.mul_one, Nat.one_mul] at hlt h3 ⊢
    refine ⟨h2, ?_, ?_⟩ <;> cases C <;>
      simp only [Bit.val_k0, Bit.val_k1, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h3 <;> omega
  | @udv_step_ge _ _ _ O NB C ha hn hge hc =>
    obtain ⟨_, hclt, hceq, hcgt⟩ := hc.spec
    obtain ⟨hnl, hnv⟩ := hn.spec
    obtain ⟨h1, h2, h3⟩ := ha.spec
    have hr := Bits.toNat_lt r
    rw [h2] at hr
    rw [hl] at hnv
    have hge' : b.toNat ≤ t.toNat := by
      cases hge
      · exact Nat.le_of_eq (hceq rfl).symm
      · exact Nat.le_of_lt (hcgt rfl)
    simp only [Bit.val_k0, Bit.val_k1, Nat.mul_zero, Nat.add_zero, Nat.one_mul] at hlt h3 ⊢
    refine ⟨h2, ?_, ?_⟩ <;> cases C <;>
      simp only [Bit.val_k0, Bit.val_k1, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h3 <;> omega
  | udv_step_lt hc =>
    have := hc.spec.2.1 rfl
    refine ⟨rfl, by simp [Bit.val_k0], this⟩

/-- Restoring long division: on strings of one width, with `0 < b`, `q` and `r` are the quotient
and remainder of `a` by `b`. The counter `f` bounds what is left of the dividend. -/
theorem Udv.spec {f a b q r : Bits} (h : Udv f a b q r) (hb : 0 < b.toNat) (hl : b.len = a.len)
    (hf : f.len ≤ a.len) (ha : a.toNat < 2 ^ f.len) :
    q.len = a.len ∧ r.len = a.len ∧ r.toNat < b.toNat ∧ a.toNat = q.toNat * b.toNat + r.toNat := by
  induction h with
  | udv_nil hz =>
    obtain ⟨h1, h2⟩ := hz.spec
    simp at ha
    exact ⟨h1, h1, by omega, by simp [h2, ha]⟩
  | @udv_cons K F X A B Q R A1 Q1 R1 T C D Q0 Lost hs hsh hst hadd _ hsn ih =>
    obtain ⟨hA1l, hA1v⟩ := hsn.spec
    simp only [Bit.val_k0, Nat.mul_zero, Nat.add_zero] at hA1v
    simp only [Bits.len_bc] at hl hf
    simp only [Bits.toNat_bc, Bits.len_bc, Nat.pow_succ] at ha
    have hAlt : A.toNat < 2 ^ F.len := by have := X.val_le; omega
    obtain ⟨hq1l, hr1l, hr1, hdiv⟩ := ih hb (by omega) (by omega) (by omega)
    obtain ⟨_, hTl, hT⟩ := hadd.spec
    rw [hr1l, hA1l] at hT hTl
    obtain ⟨hRl, hRv, hR⟩ := hst.spec (by rw [hTl]; omega) (by rw [hTl]; have := X.val_le; omega)
    rw [hTl] at hRv hRl
    -- the shift drops nothing: q1 < 2 ^ (w - 1)
    obtain ⟨Iq, hQ0, hun⟩ : ∃ I, Q0 = .bc .k0 I ∧ Unsnoc Q1 I Lost := by
      cases hsh; exact ⟨_, rfl, by assumption⟩
    subst hQ0
    obtain ⟨hul, huv⟩ := hun.spec
    have hq1le : Q1.toNat ≤ A.toNat := by
      rw [hA1v] at hdiv
      have : Q1.toNat ≤ Q1.toNat * B.toNat := Nat.le_mul_of_pos_right _ hb
      omega
    have hpow : 2 ^ F.len ≤ 2 ^ Iq.len := Nat.pow_le_pow_right (by decide) (by omega)
    have hlost : Lost = .k0 := by
      cases Lost
      · rfl
      · simp only [Bit.val_k1, Nat.mul_one] at huv; omega
    subst hlost
    simp only [Bit.val_k0, Nat.mul_zero, Nat.add_zero] at huv
    cases hs with
    | udv_set_def =>
      refine ⟨by simp only [Bits.len_bc]; omega, by simp only [Bits.len_bc]; omega, hR, ?_⟩
      simp only [Bits.toNat_bc]
      rw [hA1v] at hdiv
      rw [← huv]
      have hx := X.val_le
      generalize hP : Q1.toNat * B.toNat = P at hdiv
      have hmul : (2 * Q1.toNat + D.val) * B.toNat = 2 * P + D.val * B.toNat := by
        rw [← hP, Nat.add_mul, Nat.mul_assoc]
      rw [hmul]
      omega

/-- Unsigned division by a non-zero divisor: quotient and remainder. -/
theorem Udiv.spec {a b q r : Bits} (h : Udiv a b q r) (hb : 0 < b.toNat) (hl : b.len = a.len) :
    q.len = a.len ∧ r.len = a.len ∧ r.toNat < b.toNat ∧ a.toNat = q.toNat * b.toNat + r.toNat := by
  cases h with
  | udiv_def hu => exact hu.spec hb hl (Nat.le_refl _) (Bits.toNat_lt a)

/-- Unsigned division (`idiv` on an unsigned type) is `udiv`, and never overflows. -/
theorem Idiv.u {a b q r : Bits} {f : Bit} (h : Idiv .sg_u a b q r f) : Udiv a b q r := by
  cases h; assumption

theorem Idiv.u_flag {a b q r : Bits} {f : Bit} (h : Idiv .sg_u a b q r f) : f = .k0 := by
  cases h; rfl

end LambdaHoare.Rust.Llbc
