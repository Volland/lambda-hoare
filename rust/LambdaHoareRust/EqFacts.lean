import LambdaHoareRust.DetFacts

/-!
What the semantics' equality tests mean: a test that answers `k1` was given equal arguments.
Untrusted, proved over the export; used to read an opaque call's trace event (`evmatch`).
-/

namespace LambdaHoare.Rust.Llbc

theorem Band.k1 {a b : Bit} (h : Band a b .k1) : a = .k1 ∧ b = .k1 := by
  cases h; exact ⟨rfl, rfl⟩

theorem Beq.eq {x y : Bit} (h : Beq x y .k1) : x = y := by
  cases h <;> rfl

theorem Neq.eq {m n : Num} {k : Bit} (h : Neq m n k) : k = .k1 → m = n := by
  induction h with
  | neq_zz => intro; rfl
  | neq_zs => intro h; cases h
  | neq_sz => intro h; cases h
  | neq_ss _ ih => intro hk; rw [ih hk]

theorem Bseq.eq {a b : Bits} {k : Bit} (h : Bseq a b k) : k = .k1 → a = b := by
  induction h with
  | bseq_nil => intro; rfl
  | bseq_cons hb _ hx ih =>
    intro hk; subst hk
    obtain ⟨h1, h2⟩ := hb.k1; subst h1; subst h2
    rw [hx.eq, ih rfl]
  | bseq_nil_cons => intro h; cases h
  | bseq_cons_nil => intro h; cases h

theorem Nseq.eq {a b : Nums} {k : Bit} (h : Nseq a b k) : k = .k1 → a = b := by
  induction h with
  | nseq_nil => intro; rfl
  | nseq_cons hb _ hm ih =>
    intro hk; subst hk
    obtain ⟨h1, h2⟩ := hb.k1
    rw [hm.eq h1, ih h2]
  | nseq_nil_cons => intro h; cases h
  | nseq_cons_nil => intro h; cases h

theorem Iteq.eq {t u : Ity} {k : Bit} (h : Iteq t u k) : k = .k1 → t = u := by
  cases h with
  | iteq_same => intro; rfl
  | iteq_diff => intro h; cases h

theorem Pseq.eq {p q : Pstep} {k : Bit} (h : Pseq p q k) : k = .k1 → p = q := by
  cases h with
  | pseq_deref => intro; rfl
  | pseq_field hb h2 h1 =>
    intro hk; subst hk
    obtain ⟨k1, k2⟩ := hb.k1
    rw [h1.eq k1, h2.eq k2]
  | pseq_index hb => intro hk; rw [hb.eq hk]
  | _ => intro h; cases h

theorem Rpeq.eq {r s : Rpath} {k : Bit} (h : Rpeq r s k) : k = .k1 → r = s := by
  induction h with
  | rpeq_nil => intro; rfl
  | rpeq_cons hb _ hp ih =>
    intro hk; subst hk
    obtain ⟨h1, h2⟩ := hb.k1
    rw [hp.eq h1, ih h2]
  | rpeq_nil_cons => intro h; cases h
  | rpeq_cons_nil => intro h; cases h

/-- `veq` answers `k1` only on equal values. -/
theorem Veq.eq {v w : Val} {k : Bit} (h : Veq v w k) : k = .k1 → v = w := by
  induction h with
  | veq_kinds => intro h; cases h
  | veq_bot => intro; rfl
  | veq_bool hb => intro hk; subst hk; rw [hb.eq]
  | veq_int hb h2 h1 =>
    intro hk; subst hk
    obtain ⟨k1, k2⟩ := hb.k1
    rw [h1.eq k1, h2.eq k2]
  | veq_adt hb _ hn ih =>
    intro hk; subst hk
    obtain ⟨k1, k2⟩ := hb.k1
    rw [hn.eq k1, ih k2]
  | veq_nil => intro; rfl
  | veq_cons hb _ _ ih2 ih1 =>
    intro hk; subst hk
    obtain ⟨k1, k2⟩ := hb.k1
    rw [ih1 k1, ih2 k2]
  | veq_array _ ih => intro hk; rw [ih hk]
  | veq_box _ ih => intro hk; rw [ih hk]
  | veq_mloan hn => intro hk; rw [hn.eq hk]
  | veq_sloan hb _ hn ih =>
    intro hk; subst hk
    obtain ⟨k1, k2⟩ := hb.k1
    rw [hn.eq k1, ih k2]
  | veq_mborrow hb _ hn ih =>
    intro hk; subst hk
    obtain ⟨k1, k2⟩ := hb.k1
    rw [hn.eq k1, ih k2]
  | veq_sborrow hb hr hn =>
    intro hk; subst hk
    obtain ⟨k1, k2⟩ := hb.k1
    rw [hn.eq k1, hr.eq k2]

/-! The same, as forward lemmas for `inv_tac`. -/

theorem Neq.eq1 {m n : Num} (h : Neq m n .k1) : m = n := h.eq rfl
theorem Veq.eq1 {v w : Val} (h : Veq v w .k1) : v = w := h.eq rfl

/-! Kinds: a kind is not different from itself. Forward lemmas for `inv_tac`. -/

theorem Kne.irrefl {k : Kd} (h : Kne k k) : False := by
  cases h with
  | kne_def hn h2 h1 => cases h1 <;> cases h2 <;> exact Nne.irrefl hn

theorem Kout2.not_left {k b : Kd} (h : Kout2 k k b) : False := by
  cases h with | kout2_def _ h => exact Kne.irrefl h
theorem Kout2.not_right {k a : Kd} (h : Kout2 k a k) : False := by
  cases h with | kout2_def h _ => exact Kne.irrefl h
theorem Kout3.not_1 {k b c : Kd} (h : Kout3 k k b c) : False := by
  cases h with | kout3_def _ _ h => exact Kne.irrefl h
theorem Kout3.not_2 {k a c : Kd} (h : Kout3 k a k c) : False := by
  cases h with | kout3_def _ h _ => exact Kne.irrefl h
theorem Kout3.not_3 {k a b : Kd} (h : Kout3 k a b k) : False := by
  cases h with | kout3_def h _ _ => exact Kne.irrefl h
theorem Kout4.not_1 {k b c d : Kd} (h : Kout4 k k b c d) : False := by
  cases h with | kout4_def _ _ _ h => exact Kne.irrefl h
theorem Kout4.not_2 {k a c d : Kd} (h : Kout4 k a k c d) : False := by
  cases h with | kout4_def _ _ h _ => exact Kne.irrefl h
theorem Kout4.not_3 {k a b d : Kd} (h : Kout4 k a b k d) : False := by
  cases h with | kout4_def _ h _ _ => exact Kne.irrefl h
theorem Kout4.not_4 {k a b c : Kd} (h : Kout4 k a b c k) : False := by
  cases h with | kout4_def h _ _ _ => exact Kne.irrefl h

end LambdaHoare.Rust.Llbc
