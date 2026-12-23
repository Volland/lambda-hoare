import LambdaHoareRust.Total.State

/-!
Totality of the interpreter's accesses (R1c): reading and replacing a value at a path, locating a
place, and `acc`, which ends the loans in the way until the place is free. Untrusted:
kernel-checked.
-/

set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LambdaHoare.Rust.Llbc

theorem Val.size_pos (v : Val) : 1 ≤ sizeOf v := by have := v.loans_le; omega
theorem Rpath.size_pos (r : Rpath) : 1 ≤ sizeOf r := by cases r <;> simp <;> omega
theorem Num.size_pos (r : Num) : 1 ≤ sizeOf r := by cases r <;> simp <;> omega

/-- `b` is zero, or it is not and `bdec` gives its predecessor. -/
theorem index_step {n} (b : Bits) (h : b.len + 3 ≤ n) :
    (∃ p, Iszero? n b = some p) ∨
    (Iszero? n b = none ∧ ∃ p b' q, Nonzero? n b = some p ∧ Bdec? n b = some ⟨b', q⟩ ∧ b'.len = b.len) := by
  obtain ⟨⟨b', q⟩, e, l⟩ := Bdec?_sat (n := n) b h
  cases ez : Iszero? n b with
  | some p => exact .inl ⟨p, rfl⟩
  | none =>
    rcases Iszero?_or (n := n) b (by omega) with ⟨p, e1, -⟩ | ⟨p, e1, -⟩
    · simp [ez] at e1
    · exact .inr ⟨rfl, p, b', q, e1, e, l⟩

/-- The loan that blocks a path is one of the value's. -/
def Vst.Le : Vst → Nat → Prop
  | .vs_blk l, k => sizeOf l < k
  | _, _ => True
theorem Vst.Le.mono {o : Vst} {a b : Nat} (h : o.Le a) (hab : a ≤ b) : o.Le b := by
  cases o <;> simp only [Vst.Le] at * <;> omega

mutual
theorem Vat?_sat : ∀ {n} (v : Val) (r : Rpath), v.WF → sizeOf v + sizeOf r + 20 ≤ n →
    Sat (Vat? n v r) fun x => x.1.WF ∧ sizeOf x.1 ≤ sizeOf v ∧ x.2.1.Le (sizeOf v)
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, v, .rp_nil, hv, h => by
    obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
    by_cases hk : v.kd = .kd_mloan
    · cases v <;> simp [Val.kd] at hk; simp [Vat?, Val.WF, Vst.Le]
    · obtain ⟨⟨q⟩, e1, -⟩ := Kne?_sat (n := n) v.kd .kd_mloan hk (by omega)
      cases v <;> simp only [Val.kd, not_true] at hk e1 ek <;> simp [Vat?, ek, e1, Vst.Le] <;> exact hv
  | n + 1, v, .rp_cons s r, hv, h => by
    simp at h
    obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
    have hp := v.size_pos
    by_cases h1 : v.kd = .kd_mloan
    · cases v <;> simp [Val.kd] at h1; simp [Vat?, Val.WF, Vst.Le]
    by_cases h2 : v.kd = .kd_sloan
    · cases v <;> simp [Val.kd] at h2; rename_i ls v
      simp at h
      obtain ⟨⟨w, st, _⟩, e, l1, l2, l3⟩ := Vat?_sat (n := n) v (.rp_cons s r) hv.2 (by simp; omega)
      simp [Vat?, e] at l1 l2 l3 ⊢; exact ⟨l1, by omega, l3.mono (by omega)⟩
    cases s with
    | sp_deref =>
      by_cases h3 : v.kd = .kd_mborrow
      · cases v <;> simp [Val.kd] at h3; rename_i l v
        simp at h
        obtain ⟨⟨w, st, _⟩, e, l1, l2, l3⟩ := Vat?_sat (n := n) v r hv (by omega)
        simp [Vat?, e] at l1 l2 l3 ⊢; exact ⟨l1, by omega, l3.mono (by omega)⟩
      by_cases h4 : v.kd = .kd_box
      · cases v <;> simp [Val.kd] at h4; rename_i v
        simp at h
        obtain ⟨⟨w, st, _⟩, e, l1, l2, l3⟩ := Vat?_sat (n := n) v r hv (by omega)
        simp [Vat?, e] at l1 l2 l3 ⊢; exact ⟨l1, by omega, l3.mono (by omega)⟩
      obtain ⟨⟨q⟩, e1, -⟩ := Kout4?_sat (n := n) v.kd .kd_mloan .kd_sloan .kd_mborrow .kd_box h1 h2 h3 h4 (by omega)
      cases v <;> simp only [Val.kd, not_true] at h1 h2 h3 h4 e1 ek <;>
        simp [Vat?, ek, e1, Val.WF, Vst.Le] <;> omega
    | sp_field k f =>
      by_cases h3 : v.kd = .kd_adt
      · cases v <;> simp [Val.kd] at h3; rename_i k' v
        simp at h
        by_cases hk : k' = k
        · subst hk
          obtain ⟨⟨w, st, _⟩, e, l1, l2, l3⟩ := Vatn?_sat (n := n) v f r hv (by omega)
          simp [Vat?, decEq_true, e] at l1 l2 l3 ⊢; exact ⟨l1, by omega, l3.mono (by omega)⟩
        · obtain ⟨⟨q⟩, e, -⟩ := Nne?_sat (n := n) k' k hk (by have := k.size; omega)
          simp [Vat?, decEq_false hk, e, Val.WF, Vst.Le]; omega
      obtain ⟨⟨q⟩, e1, -⟩ := Kout3?_sat (n := n) v.kd .kd_mloan .kd_sloan .kd_adt h1 h2 h3 (by omega)
      cases v <;> simp only [Val.kd, not_true] at h1 h2 h3 e1 ek <;>
        simp [Vat?, ek, e1, Val.WF, Vst.Le] <;> omega
    | sp_index b =>
      by_cases h3 : v.kd = .kd_array
      · cases v <;> simp [Val.kd] at h3; rename_i v
        simp at h
        obtain ⟨⟨w, st, _⟩, e, l1, l2, l3⟩ := Vatb?_sat (n := n) v b r hv.1 (by omega)
        simp [Vat?, e] at l1 l2 l3 ⊢; exact ⟨l1, by omega, l3.mono (by omega)⟩
      obtain ⟨⟨q⟩, e1, -⟩ := Kout3?_sat (n := n) v.kd .kd_mloan .kd_sloan .kd_array h1 h2 h3 (by omega)
      cases v <;> simp only [Val.kd, not_true] at h1 h2 h3 e1 ek <;>
        simp [Vat?, ek, e1, Val.WF, Vst.Le] <;> omega
theorem Vatn?_sat : ∀ {n} (v : Val) (k : Num) (r : Rpath), v.WF →
    sizeOf v + sizeOf k + sizeOf r + 20 ≤ n →
    Sat (Vatn? n v k r) fun x => x.1.WF ∧ sizeOf x.1 ≤ sizeOf v ∧ x.2.1.Le (sizeOf v)
  | 0, _, _, _, _, h => absurd h (by omega)
  | n + 1, v, k, r, hv, h => by
    obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
    have hp := v.size_pos
    by_cases h1 : v.kd = .kd_cons
    · cases v <;> simp [Val.kd] at h1; rename_i a b
      simp at h
      cases k with
      | z =>
        obtain ⟨⟨w, st, _⟩, e, l1, l2, l3⟩ := Vat?_sat (n := n) a r hv.1 (by omega)
        simp [Vatn?, e] at l1 l2 l3 ⊢; exact ⟨l1, by omega, l3.mono (by omega)⟩
      | s k =>
        simp at h
        obtain ⟨⟨w, st, _⟩, e, l1, l2, l3⟩ := Vatn?_sat (n := n) b k r hv.2 (by omega)
        simp [Vatn?, e] at l1 l2 l3 ⊢; exact ⟨l1, by omega, l3.mono (by omega)⟩
    by_cases h2 : v.kd = .kd_nil
    · cases v <;> simp [Val.kd] at h2; simp [Vatn?, Val.WF, Vst.Le]
    obtain ⟨⟨q⟩, e1, -⟩ := Kout2?_sat (n := n) v.kd .kd_cons .kd_nil h1 h2 (by omega)
    cases v <;> simp only [Val.kd, not_true] at h1 h2 e1 ek <;>
      simp [Vatn?, ek, e1, Val.WF, Vst.Le] <;> omega
theorem Vatb?_sat : ∀ {n} (v : Val) (b : Bits) (r : Rpath), v.WF →
    sizeOf v + sizeOf b + sizeOf r + 20 ≤ n →
    Sat (Vatb? n v b r) fun x => x.1.WF ∧ sizeOf x.1 ≤ sizeOf v ∧ x.2.1.Le (sizeOf v)
  | 0, _, _, _, _, h => absurd h (by omega)
  | n + 1, v, b, r, hv, h => by
    obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
    have hp := v.size_pos
    have hb := b.size
    by_cases h1 : v.kd = .kd_cons
    · cases v <;> simp [Val.kd] at h1; rename_i a c
      simp at h
      rcases index_step (n := n) b (by omega) with ⟨⟨p⟩, e1⟩ | ⟨e0, ⟨p⟩, b', q, e1, e2, l⟩
      · obtain ⟨⟨w, st, _⟩, e, l1, l2, l3⟩ := Vat?_sat (n := n) a r hv.1 (by omega)
        simp [Vatb?, e1, e] at l1 l2 l3 ⊢; exact ⟨l1, by omega, l3.mono (by omega)⟩
      · have hb' := b'.size
        obtain ⟨⟨w, st, _⟩, e, l1, l2, l3⟩ := Vatb?_sat (n := n) c b' r hv.2 (by have := a.size_pos; omega)
        simp [Vatb?, e0, e1, e2, e] at l1 l2 l3 ⊢; exact ⟨l1, by omega, l3.mono (by omega)⟩
    by_cases h2 : v.kd = .kd_nil
    · cases v <;> simp [Val.kd] at h2; simp [Vatb?, Val.WF, Vst.Le]
    obtain ⟨⟨q⟩, e1, -⟩ := Kout2?_sat (n := n) v.kd .kd_cons .kd_nil h1 h2 (by omega)
    cases v <;> simp only [Val.kd, not_true] at h1 h2 e1 ek <;>
      simp [Vatb?, ek, e1, Val.WF, Vst.Le] <;> omega
end

/-- What replacing a value does: the new value and the old one together are no larger than what
went in, up to the `v_bot` of a path that does not fit. -/
def SetPost (v u : Val) (w o : Val) : Prop :=
  w.WF ∧ o.WF ∧ sizeOf w + sizeOf o ≤ sizeOf v + sizeOf u + 1

mutual
theorem Vset?_sat : ∀ {n} (v : Val) (r : Rpath) (u : Val), v.WF → u.WF →
    sizeOf v + sizeOf r + 20 ≤ n → Sat (Vset? n v r u) fun x => SetPost v u x.1 x.2.1
  | 0, _, _, _, _, _, h => absurd h (by omega)
  | n + 1, v, .rp_nil, u, hv, hu, h => by simp [Vset?, SetPost]; exact ⟨hu, hv, by omega⟩
  | n + 1, v, .rp_cons s r, u, hv, hu, h => by
    simp at h
    obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
    have hp := v.size_pos; have hq := u.size_pos
    by_cases h2 : v.kd = .kd_sloan
    · cases v <;> simp [Val.kd] at h2; rename_i ls v
      simp at h
      obtain ⟨⟨w, o, k, _⟩, e, l1, l2, l3⟩ := Vset?_sat (n := n) v (.rp_cons s r) u hv.2 hu (by simp; omega)
      simp [Vset?, e, SetPost] at l1 l2 l3 ⊢; exact ⟨⟨hv.1, l1⟩, l2, by omega⟩
    cases s with
    | sp_deref =>
      by_cases h3 : v.kd = .kd_mborrow
      · cases v <;> simp [Val.kd] at h3; rename_i l v
        simp at h
        obtain ⟨⟨w, o, k, _⟩, e, l1, l2, l3⟩ := Vset?_sat (n := n) v r u hv hu (by omega)
        simp [Vset?, e, SetPost] at l1 l2 l3 ⊢; exact ⟨l1, l2, by omega⟩
      by_cases h4 : v.kd = .kd_box
      · cases v <;> simp [Val.kd] at h4; rename_i v
        simp at h
        obtain ⟨⟨w, o, k, _⟩, e, l1, l2, l3⟩ := Vset?_sat (n := n) v r u hv hu (by omega)
        simp [Vset?, e, SetPost] at l1 l2 l3 ⊢; exact ⟨l1, l2, by omega⟩
      obtain ⟨⟨q⟩, e1, -⟩ := Kout3?_sat (n := n) v.kd .kd_sloan .kd_mborrow .kd_box h2 h3 h4 (by omega)
      cases v <;> simp only [Val.kd, not_true] at h2 h3 h4 e1 ek <;>
        simp [Vset?, ek, e1, SetPost] <;> first | exact ⟨hv, trivial⟩ | exact hv | trivial
    | sp_field k f =>
      by_cases h3 : v.kd = .kd_adt
      · cases v <;> simp [Val.kd] at h3; rename_i k' v
        simp at h
        by_cases hk : k' = k
        · subst hk
          obtain ⟨⟨w, o, k, _⟩, e, ⟨l1, l2, l3⟩, -⟩ := Vsetn?_sat (n := n) v f r u hv hu (by omega)
          simp [Vset?, decEq_true, e, SetPost] at l1 l2 l3 ⊢; exact ⟨l1, l2, by omega⟩
        · obtain ⟨⟨q⟩, e, -⟩ := Nne?_sat (n := n) k' k hk (by have := k.size; omega)
          simp [Vset?, decEq_false hk, e, SetPost]; exact ⟨hv, trivial⟩
      obtain ⟨⟨q⟩, e1, -⟩ := Kout2?_sat (n := n) v.kd .kd_sloan .kd_adt h2 h3 (by omega)
      cases v <;> simp only [Val.kd, not_true] at h2 h3 e1 ek <;>
        simp [Vset?, ek, e1, SetPost] <;> first | exact ⟨hv, trivial⟩ | exact hv | trivial
    | sp_index b =>
      by_cases h3 : v.kd = .kd_array
      · cases v <;> simp [Val.kd] at h3; rename_i v
        simp at h
        obtain ⟨⟨w, o, k, _⟩, e, ⟨l1, l2, l3⟩, l4⟩ := Vsetb?_sat (n := n) v b r u hv.1 hu (by omega)
        have l4 := l4 hv.2
        simp [Vset?, e, SetPost] at l1 l2 l3 l4 ⊢; exact ⟨⟨l1, l4⟩, l2, by omega⟩
      obtain ⟨⟨q⟩, e1, -⟩ := Kout2?_sat (n := n) v.kd .kd_sloan .kd_array h2 h3 (by omega)
      cases v <;> simp only [Val.kd, not_true] at h2 h3 e1 ek <;>
        simp [Vset?, ek, e1, SetPost] <;> first | exact ⟨hv, trivial⟩ | exact hv | trivial
theorem Vsetn?_sat : ∀ {n} (v : Val) (k : Num) (r : Rpath) (u : Val), v.WF → u.WF →
    sizeOf v + sizeOf k + sizeOf r + 20 ≤ n →
    Sat (Vsetn? n v k r u) fun x => SetPost v u x.1 x.2.1 ∧ (v.IsList → x.1.IsList)
  | 0, _, _, _, _, _, _, h => absurd h (by omega)
  | n + 1, v, k, r, u, hv, hu, h => by
    obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
    have hp := v.size_pos; have hq := u.size_pos
    by_cases h1 : v.kd = .kd_cons
    · cases v <;> simp [Val.kd] at h1; rename_i a b
      simp at h
      cases k with
      | z =>
        obtain ⟨⟨w, o, k, _⟩, e, l1, l2, l3⟩ := Vset?_sat (n := n) a r u hv.1 hu (by omega)
        simp [Vsetn?, e, SetPost] at l1 l2 l3 ⊢; exact ⟨⟨⟨l1, hv.2⟩, l2, by omega⟩, id⟩
      | s k =>
        simp at h
        obtain ⟨⟨w, o, k, _⟩, e, ⟨l1, l2, l3⟩, l4⟩ := Vsetn?_sat (n := n) b k r u hv.2 hu (by omega)
        simp [Vsetn?, e, SetPost] at l1 l2 l3 l4 ⊢; exact ⟨⟨⟨hv.1, l1⟩, l2, by omega⟩, l4⟩
    by_cases h2 : v.kd = .kd_nil
    · cases v <;> simp [Val.kd] at h2; simp [Vsetn?, Val.WF, SetPost]
    obtain ⟨⟨q⟩, e1, -⟩ := Kout2?_sat (n := n) v.kd .kd_cons .kd_nil h1 h2 (by omega)
    cases v <;> simp only [Val.kd, not_true] at h1 h2 e1 ek <;>
      simp [Vsetn?, ek, e1, SetPost] <;> first | exact ⟨hv, trivial⟩ | exact hv | trivial
theorem Vsetb?_sat : ∀ {n} (v : Val) (b : Bits) (r : Rpath) (u : Val), v.WF → u.WF →
    sizeOf v + sizeOf b + sizeOf r + 20 ≤ n →
    Sat (Vsetb? n v b r u) fun x => SetPost v u x.1 x.2.1 ∧ (v.IsList → x.1.IsList)
  | 0, _, _, _, _, _, _, h => absurd h (by omega)
  | n + 1, v, b, r, u, hv, hu, h => by
    obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
    have hp := v.size_pos; have hq := u.size_pos
    have hb := b.size
    by_cases h1 : v.kd = .kd_cons
    · cases v <;> simp [Val.kd] at h1; rename_i a c
      simp at h
      rcases index_step (n := n) b (by omega) with ⟨⟨p⟩, e1⟩ | ⟨e0, ⟨p⟩, b', q, e1, e2, l⟩
      · obtain ⟨⟨w, o, k, _⟩, e, l1, l2, l3⟩ := Vset?_sat (n := n) a r u hv.1 hu (by omega)
        simp [Vsetb?, e1, e, SetPost] at l1 l2 l3 ⊢; exact ⟨⟨⟨l1, hv.2⟩, l2, by omega⟩, id⟩
      · have hb' := b'.size
        obtain ⟨⟨w, o, k, _⟩, e, ⟨l1, l2, l3⟩, l4⟩ := Vsetb?_sat (n := n) c b' r u hv.2 hu (by have := a.size_pos; omega)
        simp [Vsetb?, e0, e1, e2, e, SetPost] at l1 l2 l3 l4 ⊢; exact ⟨⟨⟨hv.1, l1⟩, l2, by omega⟩, l4⟩
    by_cases h2 : v.kd = .kd_nil
    · cases v <;> simp [Val.kd] at h2; simp [Vsetb?, Val.WF, SetPost]
    obtain ⟨⟨q⟩, e1, -⟩ := Kout2?_sat (n := n) v.kd .kd_cons .kd_nil h1 h2 (by omega)
    cases v <;> simp only [Val.kd, not_true] at h1 h2 e1 ek <;>
      simp [Vsetb?, ek, e1, SetPost] <;> first | exact ⟨hv, trivial⟩ | exact hv | trivial
end

/-- The loan an obstruction names is one of the value's. -/
def Obs.Le : Obs → Nat → Prop
  | .ob_none, _ => True
  | .ob_ml l, k | .ob_sl l, k => sizeOf l ≤ k
theorem Obs.Le.mono {o : Obs} {a b : Nat} (h : o.Le a) (hab : a ≤ b) : o.Le b := by
  cases o <;> simp only [Obs.Le] at * <;> omega

theorem Dob?_sat : ∀ {n} (m : Mode) (v : Val), v.WF → sizeOf v ≤ n →
    Sat (Dob? n m v) fun x => x.1.Le (sizeOf v)
  | 0, _, v, _, h => absurd h (by have := v.size_pos; omega)
  | n + 1, m, .v_bot, _, _ => by simp [Dob?, Obs.Le]
  | n + 1, m, .v_bool _, _, _ => by simp [Dob?, Obs.Le]
  | n + 1, m, .v_int _ _, _, _ => by simp [Dob?, Obs.Le]
  | n + 1, m, .v_nil, _, _ => by simp [Dob?, Obs.Le]
  | n + 1, m, .v_sborrow _ _, _, _ => by simp [Dob?, Obs.Le]
  | n + 1, m, .v_mloan _, _, _ => by simp [Dob?, Obs.Le]
  | n + 1, m, .v_adt _ v, hv, h => by
    obtain ⟨⟨o, _⟩, e, l⟩ := Dob?_sat (n := n) m v hv (by simp at h; omega)
    simp [Dob?, e] at l ⊢; exact l.mono (by omega)
  | n + 1, m, .v_array v, hv, h => by
    obtain ⟨⟨o, _⟩, e, l⟩ := Dob?_sat (n := n) m v hv.1 (by simp at h; omega)
    simp [Dob?, e] at l ⊢; exact l.mono (by omega)
  | n + 1, m, .v_box v, hv, h => by
    obtain ⟨⟨o, _⟩, e, l⟩ := Dob?_sat (n := n) m v hv (by simp at h; omega)
    simp [Dob?, e] at l ⊢; exact l.mono (by omega)
  | n + 1, m, .v_mborrow _ v, hv, h => by
    obtain ⟨⟨o, _⟩, e, l⟩ := Dob?_sat (n := n) m v hv (by simp at h; omega)
    simp [Dob?, e] at l ⊢; exact l.mono (by omega)
  | n + 1, m, .v_sloan ls v, hv, h => by
    obtain ⟨⟨o, _⟩, e, l⟩ := Dob?_sat (n := n) m v hv.2 (by simp at h; omega)
    cases m with
    | m_rd => simp [Dob?, e] at l ⊢; exact l.mono (by omega)
    | m_wr =>
      cases ls with
      | ns_nil => exact absurd rfl hv.1
      | ns_cons k ls => simp [Dob?, Obs.Le]; omega
  | n + 1, m, .v_cons a b, hv, h => by
    simp at h
    have ha := a.size_pos; have hb := b.size_pos
    obtain ⟨⟨o, _⟩, e, l⟩ := Dob?_sat (n := n) m a hv.1 (by omega)
    simp at l
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨⟨o2, _⟩, e2, l2⟩ := Dob?_sat (n := n) m b hv.2 (by omega)
    simp at l2
    have ek : Sat (Dobk? (n + 1) m b o) fun x => x.1.Le (sizeOf (Val.v_cons a b)) := by
      cases o with
      | ob_none => simp [Dobk?, e2]; exact l2.mono (by omega)
      | ob_ml k => simp [Dobk?]; exact l.mono (by omega)
      | ob_sl k => simp [Dobk?]; exact l.mono (by omega)
    obtain ⟨⟨o3, _⟩, e3, l3⟩ := ek
    generalize n + 1 = n at e e3
    simp [Dob?, e, e3] at l3 ⊢; exact l3

mutual
theorem Obst?_sat : ∀ {n} (m : Mode) (v : Val) (r : Rpath), v.WF → sizeOf v + sizeOf r + 20 ≤ n →
    Sat (Obst? n m v r) fun x => x.1.Le (sizeOf v)
  | 0, _, _, _, _, h => absurd h (by omega)
  | n + 1, m, v, .rp_nil, hv, h => by
    obtain ⟨⟨o, _⟩, e, l⟩ := Dob?_sat (n := n) m v hv (by omega)
    simp [Obst?, e]; exact l
  | n + 1, m, v, .rp_cons s r, hv, h => by
    simp at h
    obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
    by_cases h1 : v.kd = .kd_mloan
    · cases v <;> simp [Val.kd] at h1; simp [Obst?, Obs.Le]
    by_cases h2 : v.kd = .kd_sloan
    · cases v <;> simp [Val.kd] at h2; rename_i ls v
      simp at h
      obtain ⟨⟨o, _⟩, e, l⟩ := Obst?_sat (n := n) m v (.rp_cons s r) hv.2 (by simp; omega)
      cases m with
      | m_rd => simp [Obst?, e] at l ⊢; exact l.mono (by omega)
      | m_wr =>
        cases ls with
        | ns_nil => exact absurd rfl hv.1
        | ns_cons k ls => simp [Obst?, Obs.Le]; omega
    cases s with
    | sp_deref =>
      by_cases h3 : v.kd = .kd_mborrow
      · cases v <;> simp [Val.kd] at h3; rename_i l v
        simp at h
        obtain ⟨⟨o, _⟩, e, l⟩ := Obst?_sat (n := n) m v r hv (by omega)
        simp [Obst?, e] at l ⊢; exact l.mono (by omega)
      by_cases h4 : v.kd = .kd_box
      · cases v <;> simp [Val.kd] at h4; rename_i v
        simp at h
        obtain ⟨⟨o, _⟩, e, l⟩ := Obst?_sat (n := n) m v r hv (by omega)
        simp [Obst?, e] at l ⊢; exact l.mono (by omega)
      obtain ⟨⟨q⟩, e1, -⟩ := Kout4?_sat (n := n) v.kd .kd_mloan .kd_sloan .kd_mborrow .kd_box h1 h2 h3 h4 (by omega)
      cases v <;> simp only [Val.kd, not_true] at h1 h2 h3 h4 e1 ek <;>
        simp [Obst?, ek, e1, Obs.Le]
    | sp_field k f =>
      by_cases h3 : v.kd = .kd_adt
      · cases v <;> simp [Val.kd] at h3; rename_i k' v
        simp at h
        by_cases hk : k' = k
        · subst hk
          obtain ⟨⟨o, _⟩, e, l⟩ := Obstn?_sat (n := n) m v f r hv (by omega)
          simp [Obst?, decEq_true, e] at l ⊢; exact l.mono (by omega)
        · obtain ⟨⟨q⟩, e, -⟩ := Nne?_sat (n := n) k' k hk (by have := k.size; omega)
          simp [Obst?, decEq_false hk, e, Obs.Le]
      obtain ⟨⟨q⟩, e1, -⟩ := Kout3?_sat (n := n) v.kd .kd_mloan .kd_sloan .kd_adt h1 h2 h3 (by omega)
      cases v <;> simp only [Val.kd, not_true] at h1 h2 h3 e1 ek <;>
        simp [Obst?, ek, e1, Obs.Le]
    | sp_index b =>
      by_cases h3 : v.kd = .kd_array
      · cases v <;> simp [Val.kd] at h3; rename_i v
        simp at h
        obtain ⟨⟨o, _⟩, e, l⟩ := Obstb?_sat (n := n) m v b r hv.1 (by omega)
        simp [Obst?, e] at l ⊢; exact l.mono (by omega)
      obtain ⟨⟨q⟩, e1, -⟩ := Kout3?_sat (n := n) v.kd .kd_mloan .kd_sloan .kd_array h1 h2 h3 (by omega)
      cases v <;> simp only [Val.kd, not_true] at h1 h2 h3 e1 ek <;>
        simp [Obst?, ek, e1, Obs.Le]
theorem Obstn?_sat : ∀ {n} (m : Mode) (v : Val) (k : Num) (r : Rpath), v.WF →
    sizeOf v + sizeOf k + sizeOf r + 20 ≤ n →
    Sat (Obstn? n m v k r) fun x => x.1.Le (sizeOf v)
  | 0, _, _, _, _, _, h => absurd h (by omega)
  | n + 1, m, v, k, r, hv, h => by
    obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
    by_cases h1 : v.kd = .kd_cons
    · cases v <;> simp [Val.kd] at h1; rename_i a b
      simp at h
      cases k with
      | z =>
        obtain ⟨⟨o, _⟩, e, l⟩ := Obst?_sat (n := n) m a r hv.1 (by omega)
        simp [Obstn?, e] at l ⊢; exact l.mono (by omega)
      | s k =>
        simp at h
        obtain ⟨⟨o, _⟩, e, l⟩ := Obstn?_sat (n := n) m b k r hv.2 (by omega)
        simp [Obstn?, e] at l ⊢; exact l.mono (by omega)
    by_cases h2 : v.kd = .kd_nil
    · cases v <;> simp [Val.kd] at h2; simp [Obstn?, Obs.Le]
    obtain ⟨⟨q⟩, e1, -⟩ := Kout2?_sat (n := n) v.kd .kd_cons .kd_nil h1 h2 (by omega)
    cases v <;> simp only [Val.kd, not_true] at h1 h2 e1 ek <;> simp [Obstn?, ek, e1, Obs.Le]
theorem Obstb?_sat : ∀ {n} (m : Mode) (v : Val) (b : Bits) (r : Rpath), v.WF →
    sizeOf v + sizeOf b + sizeOf r + 20 ≤ n →
    Sat (Obstb? n m v b r) fun x => x.1.Le (sizeOf v)
  | 0, _, _, _, _, _, h => absurd h (by omega)
  | n + 1, m, v, b, r, hv, h => by
    obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
    have hb := b.size
    by_cases h1 : v.kd = .kd_cons
    · cases v <;> simp [Val.kd] at h1; rename_i a c
      simp at h
      rcases index_step (n := n) b (by omega) with ⟨⟨p⟩, e1⟩ | ⟨e0, ⟨p⟩, b', q, e1, e2, l⟩
      · obtain ⟨⟨o, _⟩, e, l⟩ := Obst?_sat (n := n) m a r hv.1 (by omega)
        simp [Obstb?, e1, e] at l ⊢; exact l.mono (by omega)
      · have hb' := b'.size
        obtain ⟨⟨o, _⟩, e, l⟩ := Obstb?_sat (n := n) m c b' r hv.2 (by have := a.size_pos; omega)
        simp [Obstb?, e0, e1, e2, e] at l ⊢; exact l.mono (by omega)
    by_cases h2 : v.kd = .kd_nil
    · cases v <;> simp [Val.kd] at h2; simp [Obstb?, Obs.Le]
    obtain ⟨⟨q⟩, e1, -⟩ := Kout2?_sat (n := n) v.kd .kd_cons .kd_nil h1 h2 (by omega)
    cases v <;> simp only [Val.kd, not_true] at h1 h2 e1 ek <;> simp [Obstb?, ek, e1, Obs.Le]
end

end LambdaHoare.Rust.Llbc
