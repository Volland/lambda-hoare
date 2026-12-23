import LambdaHoareRust.Total.Ops

/-!
Totality of the interpreter's traversals of values and states (R1c): taking and returning a loan's
value, ending loans, reading and replacing a value at a path. Each lemma also bounds the size of
what it returns, and says that ending a loan leaves fewer borrows and lenders than before, which is
why an access ends. Untrusted: kernel-checked.
-/

set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LambdaHoare.Rust.Llbc

/-- The number of `&mut` borrows and shared lenders in a value. -/
def Val.loans : Val → Nat
  | .v_adt _ fs => fs.loans
  | .v_cons h t => h.loans + t.loans
  | .v_array es => es.loans
  | .v_box v => v.loans
  | .v_sloan _ v => v.loans + 1
  | .v_mborrow _ v => v.loans + 1
  | _ => 0
theorem Val.loans_le (v : Val) : v.loans + 1 ≤ sizeOf v := by
  induction v <;> simp [Val.loans] at * <;> omega

def Frs.loans : Frs → Nat
  | .fr_nil => 0
  | .fr_cons v fs => v.loans + fs.loans
def Frs.WF : Frs → Prop
  | .fr_nil => True
  | .fr_cons v fs => v.WF ∧ fs.WF
def St.loans : St → Nat
  | .st_mk fs _ _ => fs.loans
/-- Well-formed states: every value in every frame is. -/
def St.WF : St → Prop
  | .st_mk fs _ _ => fs.WF
theorem Frs.loans_le (f : Frs) : f.loans + 1 ≤ sizeOf f := by
  induction f with
  | fr_nil => simp [Frs.loans]
  | fr_cons v f ih => have := v.loans_le; simp [Frs.loans]; omega
theorem St.loans_le (s : St) : s.loans + 1 ≤ sizeOf s := by
  cases s with | st_mk f n t => have := f.loans_le; simp [St.loans]; omega

theorem Nsmem?_sat : ∀ {n} (l : Num) (ls : Nums), sizeOf l + sizeOf ls ≤ n →
    Sat (Nsmem? n l ls) fun _ => True
  | 0, l, _, h => absurd h (by have := l.size; omega)
  | n + 1, l, .ns_nil, _ => by simp [Nsmem?]
  | n + 1, l, .ns_cons k ls, h => by
    simp at h
    by_cases hk : l = k
    · subst hk; simp [Nsmem?, decEq_true]
    · have := l.size
      obtain ⟨⟨p⟩, e1, -⟩ := Nne?_sat (n := n) l k hk (by omega)
      obtain ⟨⟨r, _⟩, e2, -⟩ := Nsmem?_sat (n := n) l ls (by have := k.size; omega)
      simp [Nsmem?, decEq_false hk, e1, e2]

def Top.WF : Top → Prop
  | .op_put _ v => v.WF
  | _ => True

/-- What a traversal does to the size (`sv` to `sw`) and the loan count (`lv` to `lw`). -/
def Acct : Top → Tout → (sv sw lv lw : Nat) → Prop
  | .op_take _, .ot_val v, sv, sw, lv, lw => v.WF ∧ sw + sizeOf v ≤ sv ∧ lw + v.loans + 1 ≤ lv
  | .op_put _ v, .ot_done, sv, sw, lv, lw => sw ≤ sv + sizeOf v ∧ lw ≤ lv + v.loans
  | .op_unwrap _, .ot_ls ls, sv, sw, lv, lw => sw + sizeOf ls ≤ sv ∧ lw + 1 ≤ lv
  | .op_find _, .ot_val v, sv, sw, lv, lw => v.WF ∧ sizeOf v ≤ sv ∧ sw ≤ sv ∧ lw ≤ lv
  | _, _, sv, sw, lv, lw => sw ≤ sv ∧ lw ≤ lv

theorem Acct.frame {op o a b c d} (k j : Nat) (h : Acct op o a b c d) :
    Acct op o (a + k) (b + k) (c + j) (d + j) := by
  cases op <;> cases o <;> simp only [Acct] at h ⊢ <;>
    first | omega | exact ⟨h.1, by omega, by omega⟩ | exact ⟨h.1, by omega, by omega, by omega⟩
theorem Acct.none {op a b c d} (h : Acct op .ot_none a b c d) : b ≤ a ∧ d ≤ c := by
  cases op <;> exact h
theorem Acct.mono {op o a b c d a' b' c' d'} (h : Acct op o a b c d) (h1 : a ≤ a') (h2 : b' ≤ b)
    (h3 : c ≤ c') (h4 : d' ≤ d) : Acct op o a' b' c' d' := by
  cases op <;> cases o <;> simp only [Acct] at h ⊢ <;>
    first | omega | exact ⟨h.1, by omega, by omega⟩ | exact ⟨h.1, by omega, by omega, by omega⟩
theorem Acct.refl {op a c} : Acct op .ot_none a a c c := by cases op <;> simp [Acct]

theorem Tv?_sat : ∀ {n} (op : Top) (v : Val), op.WF → v.WF → sizeOf op + sizeOf v ≤ n →
    Sat (Tv? n op v) fun r => r.1.WF ∧ (v.IsList → r.1.IsList) ∧
      Acct op r.2.1 (sizeOf v) (sizeOf r.1) v.loans r.1.loans
  | 0, op, v, _, _, h => absurd h (by have := v.loans_le; omega)
  | n + 1, op, .v_bot, _, _, _ => by simp [Tv?, Val.WF, Acct.refl]
  | n + 1, op, .v_bool _, _, _, _ => by simp [Tv?, Val.WF, Acct.refl]
  | n + 1, op, .v_int _ _, _, hv, _ => by simp [Tv?, Acct.refl]; exact hv
  | n + 1, op, .v_nil, _, _, _ => by simp [Tv?, Val.WF, Acct.refl]
  | n + 1, op, .v_adt k fs, ho, hv, h => by
    obtain ⟨⟨w, o, _⟩, e, l1, l2, l3⟩ := Tv?_sat (n := n) op fs ho hv (by simp at h; omega)
    simp only at l1 l2 l3
    simp [Tv?, e]
    exact ⟨l1, id, by have := l3.frame (1 + sizeOf k) 0; simp [Val.loans]; exact this.mono (by omega) (by omega) (by omega) (by omega)⟩
  | n + 1, op, .v_array fs, ho, hv, h => by
    obtain ⟨⟨w, o, _⟩, e, l1, l2, l3⟩ := Tv?_sat (n := n) op fs ho hv.1 (by simp at h; omega)
    simp only at l1 l2 l3
    simp [Tv?, e]
    exact ⟨⟨l1, l2 hv.2⟩, id, by have := l3.frame 1 0; simp [Val.loans]; exact this.mono (by omega) (by omega) (by omega) (by omega)⟩
  | n + 1, op, .v_box fs, ho, hv, h => by
    obtain ⟨⟨w, o, _⟩, e, l1, l2, l3⟩ := Tv?_sat (n := n) op fs ho hv (by simp at h; omega)
    simp only at l1 l2 l3
    simp [Tv?, e]
    exact ⟨l1, id, by have := l3.frame 1 0; simp [Val.loans]; exact this.mono (by omega) (by omega) (by omega) (by omega)⟩
  | n + 1, op, .v_cons a b, ho, hv, h => by
    simp at h
    have ha := a.loans_le
    obtain ⟨⟨w, o, _⟩, e, l1, l2, l3⟩ := Tv?_sat (n := n) op a ho hv.1 (by omega)
    simp only at l1 l2 l3
    by_cases hn : o = .ot_none
    · subst hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := b.loans_le; omega⟩
      obtain ⟨⟨u, o, p⟩, e2, m1, m2, m3⟩ := Tv?_sat (n := n) op b ho hv.2 (by omega)
      simp only at m1 m2 m3
      have ek : Tvk? (n + 1) op b .ot_none = some ⟨u, o, .tvk_none p⟩ := by simp [Tvk?, e2]
      rw [Tv?]; simp [e, ek]
      have := l3.none
      exact ⟨⟨l1, m1⟩, m2, by
        have := m3.frame (1 + sizeOf a) a.loans
        simp [Val.loans]; exact this.mono (by omega) (by omega) (by omega) (by omega)⟩
    · have ek : ∃ p, Tvk? n op b o = some ⟨b, o, p⟩ := by
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := b.loans_le; omega⟩
        cases o <;> first | exact absurd rfl hn | exact ⟨_, rfl⟩
      obtain ⟨p, ek⟩ := ek
      rw [Tv?]; simp [e, ek]
      exact ⟨⟨l1, hv.2⟩, id, by
        have := l3.frame (1 + sizeOf b) b.loans
        simp [Val.loans]; exact this.mono (by omega) (by omega) (by omega) (by omega)⟩
  | n + 1, op, .v_mborrow l v, ho, hv, h => by
    simp at h
    have hs := v.loans_le
    obtain ⟨⟨w, o, _⟩, e, l1, l2, l3⟩ := Tv?_sat (n := n) op v ho hv (by omega)
    simp only at l1 l2 l3
    have fin : Acct op o (sizeOf (Val.v_mborrow l v)) (sizeOf (Val.v_mborrow l w))
        (Val.v_mborrow l v).loans (Val.v_mborrow l w).loans := by
      have := l3.frame (1 + sizeOf l) 1
      simp [Val.loans]; exact this.mono (by omega) (by omega) (by omega) (by omega)
    by_cases hop : ∃ k, op = .op_take k
    · obtain ⟨k, rfl⟩ := hop
      by_cases hk : k = l
      · subst hk
        simp [Tv?, decEq_true, Val.WF, Acct, Val.IsList, Val.loans]
        have := k.size
        exact hv
      · have := k.size
        obtain ⟨⟨p⟩, e2, -⟩ := Nne?_sat (n := n) k l hk (by simp at h; omega)
        simp [Tv?, decEq_false hk, e2, e]
        exact ⟨l1, id, by simpa using fin⟩
    · have en : ∃ p, Not_take? n op = some ⟨p⟩ := by
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        cases op <;> first | exact absurd ⟨_, rfl⟩ hop | exact ⟨_, rfl⟩
      obtain ⟨p, en⟩ := en
      cases op <;> first | exact absurd ⟨_, rfl⟩ hop | (simp [Tv?, en, e]; exact ⟨l1, id, by simpa using fin⟩)
  | n + 1, op, .v_mloan l, ho, hv, h => by
    simp at h
    have hl := l.size
    cases op with
    | op_put k v =>
      by_cases hk : k = l
      · subst hk
        simp [Tv?, decEq_true, Acct, Val.IsList, Val.loans]
        exact ho
      · obtain ⟨⟨p⟩, e2, -⟩ := Nne?_sat (n := n) k l hk (by have := v.loans_le; simp at h; omega)
        simp [Tv?, decEq_false hk, e2, Val.WF, Acct]
    | op_take k => obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [Tv?, Not_put?, Val.WF, Acct]
    | op_kill k => obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [Tv?, Not_put?, Val.WF, Acct]
    | op_unwrap k => obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [Tv?, Not_put?, Val.WF, Acct]
    | op_find k => obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [Tv?, Not_put?, Val.WF, Acct]
  | n + 1, op, .v_sborrow l r, ho, hv, h => by
    simp at h
    have hl := l.size
    cases op with
    | op_kill k =>
      obtain ⟨⟨b, p⟩, e2, -⟩ := Nsmem?_sat (n := n) l k (by simp at h; omega)
      cases b <;> simp [Tv?, e2, Val.WF, Acct, Val.loans, Val.IsList]; omega
    | op_take k => obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [Tv?, Not_kill?, Val.WF, Acct]
    | op_put k v => obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [Tv?, Not_kill?, Val.WF, Acct]
    | op_unwrap k => obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [Tv?, Not_kill?, Val.WF, Acct]
    | op_find k => obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; simp [Tv?, Not_kill?, Val.WF, Acct]
  | n + 1, op, .v_sloan ls v, ho, hv, h => by
    simp at h
    have hs := v.loans_le
    obtain ⟨⟨w, o, _⟩, e, l1, l2, l3⟩ := Tv?_sat (n := n) op v ho hv.2 (by omega)
    simp only at l1 l2 l3
    have fin : Acct op o (sizeOf (Val.v_sloan ls v)) (sizeOf (Val.v_sloan ls w))
        (Val.v_sloan ls v).loans (Val.v_sloan ls w).loans := by
      have := l3.frame (1 + sizeOf ls) 1
      simp [Val.loans]; exact this.mono (by omega) (by omega) (by omega) (by omega)
    cases op with
    | op_unwrap k =>
      obtain ⟨⟨b, p⟩, e2, -⟩ := Nsmem?_sat (n := n) k ls (by simp at h; omega)
      cases b
      · simp [Tv?, e2, e]; exact ⟨⟨hv.1, l1⟩, id, by simpa using fin⟩
      · simp [Tv?, e2, Acct, Val.IsList, Val.loans]; exact ⟨hv.2, by omega⟩
    | op_find k =>
      obtain ⟨⟨b, p⟩, e2, -⟩ := Nsmem?_sat (n := n) k ls (by simp at h; omega)
      cases b
      · simp [Tv?, e2, e]; exact ⟨⟨hv.1, l1⟩, id, by simpa using fin⟩
      · simp [Tv?, e2, Acct, Val.IsList, Val.loans]; exact ⟨hv, hv.2⟩
    | op_take k =>
      have en : ∃ p, Not_uf? n (.op_take k) = some ⟨p⟩ := by fuel n; exact ⟨_, rfl⟩
      obtain ⟨p, en⟩ := en; simp [Tv?, en, e]; exact ⟨⟨hv.1, l1⟩, id, by simpa using fin⟩
    | op_put k u =>
      have en : ∃ p, Not_uf? n (.op_put k u) = some ⟨p⟩ := by fuel n; exact ⟨_, rfl⟩
      obtain ⟨p, en⟩ := en; simp [Tv?, en, e]; exact ⟨⟨hv.1, l1⟩, id, by simpa using fin⟩
    | op_kill k =>
      have en : ∃ p, Not_uf? n (.op_kill k) = some ⟨p⟩ := by fuel n; exact ⟨_, rfl⟩
      obtain ⟨p, en⟩ := en; simp [Tv?, en, e]; exact ⟨⟨hv.1, l1⟩, id, by simpa using fin⟩

theorem Tf?_sat : ∀ {n} (op : Top) (f : Frs), op.WF → f.WF → sizeOf op + sizeOf f ≤ n →
    Sat (Tf? n op f) fun r => r.1.WF ∧ Acct op r.2.1 (sizeOf f) (sizeOf r.1) f.loans r.1.loans
  | 0, op, f, _, _, h => absurd h (by have := f.loans_le; omega)
  | n + 1, op, .fr_nil, _, _, _ => by simp [Tf?, Frs.WF, Acct.refl]
  | n + 1, op, .fr_cons a b, ho, hv, h => by
    simp at h
    have ha := a.loans_le; have hb := b.loans_le
    obtain ⟨⟨w, o, _⟩, e, l1, -, l3⟩ := Tv?_sat (n := n) op a ho hv.1 (by omega)
    simp only at l1 l3
    by_cases hn : o = .ot_none
    · subst hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨⟨u, o, p⟩, e2, m1, m3⟩ := Tf?_sat (n := n) op b ho hv.2 (by omega)
      simp only at m1 m3
      have ek : Tfk? (n + 1) op b .ot_none = some ⟨u, o, .tfk_none p⟩ := by simp [Tfk?, e2]
      rw [Tf?]; simp [e, ek]
      have := l3.none
      exact ⟨⟨l1, m1⟩, by
        have := m3.frame (1 + sizeOf a) a.loans
        simp [Frs.loans]; exact this.mono (by omega) (by omega) (by omega) (by omega)⟩
    · have ek : ∃ p, Tfk? n op b o = some ⟨b, o, p⟩ := by
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        cases o <;> first | exact absurd rfl hn | exact ⟨_, rfl⟩
      obtain ⟨p, ek⟩ := ek
      rw [Tf?]; simp [e, ek]
      exact ⟨⟨l1, hv.2⟩, by
        have := l3.frame (1 + sizeOf b) b.loans
        simp [Frs.loans]; exact this.mono (by omega) (by omega) (by omega) (by omega)⟩
theorem Ts?_sat {n} (op : Top) (s : St) (ho : op.WF) (hs : s.WF) (h : sizeOf op + sizeOf s ≤ n) :
    Sat (Ts? n op s) fun r => r.1.WF ∧ Acct op r.2.1 (sizeOf s) (sizeOf r.1) s.loans r.1.loans := by
  have := s.loans_le
  fuel n
  cases s with
  | st_mk f k t =>
    simp at h
    obtain ⟨⟨g, o, _⟩, e, l1, l3⟩ := Tf?_sat (n := n) op f ho hs (by omega)
    simp only at l1 l3
    simp [Ts?, e]
    exact ⟨l1, by
      have := l3.frame (1 + sizeOf k + sizeOf t) 0
      simp [St.loans]; exact this.mono (by omega) (by omega) (by omega) (by omega)⟩

/-- Putting a value back adds at most the value. -/
theorem Ts?_put {n} (l : Num) (v : Val) (s : St) (hv : v.WF) (hs : s.WF)
    (h : 1 + sizeOf l + sizeOf v + sizeOf s ≤ n) :
    Sat (Ts? n (.op_put l v) s) fun r => r.1.WF ∧ sizeOf r.1 ≤ sizeOf s + sizeOf v ∧
      r.1.loans ≤ s.loans + v.loans :=
  (Ts?_sat (n := n) (.op_put l v) s hv hs (by simp; omega)).imp fun r ⟨h1, h2⟩ => by
    refine ⟨h1, ?_⟩
    obtain ⟨w, o, p⟩ := r
    cases o <;> simp only [Acct] at h2 ⊢ <;> omega

theorem Rel?_sat : ∀ {n} (v : Val) (s : St), v.WF → s.WF → 2 * sizeOf v + sizeOf s ≤ n →
    Sat (Rel? n v s) fun r => r.1.WF ∧ sizeOf r.1 ≤ sizeOf s + sizeOf v ∧
      r.1.loans ≤ s.loans + v.loans
  | 0, v, s, _, _, h => absurd h (by have := v.loans_le; omega)
  | n + 1, .v_bot, s, _, hs, _ => by simp [Rel?]; exact hs
  | n + 1, .v_bool _, s, _, hs, _ => by simp [Rel?]; exact hs
  | n + 1, .v_int _ _, s, _, hs, _ => by simp [Rel?]; exact hs
  | n + 1, .v_nil, s, _, hs, _ => by simp [Rel?]; exact hs
  | n + 1, .v_mloan _, s, _, hs, _ => by simp [Rel?]; exact hs
  | n + 1, .v_sborrow _ _, s, _, hs, _ => by simp [Rel?]; exact hs
  | n + 1, .v_adt k v, s, hv, hs, h => by
    simp at h
    obtain ⟨⟨r, _⟩, e, l1, l2, l3⟩ := Rel?_sat (n := n) v s hv hs (by omega)
    simp only at l1 l2 l3
    simp [Rel?, e, Val.loans]; exact ⟨l1, by omega, by omega⟩
  | n + 1, .v_array v, s, hv, hs, h => by
    simp at h
    obtain ⟨⟨r, _⟩, e, l1, l2, l3⟩ := Rel?_sat (n := n) v s hv.1 hs (by omega)
    simp only at l1 l2 l3
    simp [Rel?, e, Val.loans]; exact ⟨l1, by omega, by omega⟩
  | n + 1, .v_box v, s, hv, hs, h => by
    simp at h
    obtain ⟨⟨r, _⟩, e, l1, l2, l3⟩ := Rel?_sat (n := n) v s hv hs (by omega)
    simp only at l1 l2 l3
    simp [Rel?, e, Val.loans]; exact ⟨l1, by omega, by omega⟩
  | n + 1, .v_sloan _ v, s, hv, hs, h => by
    simp at h
    obtain ⟨⟨r, _⟩, e, l1, l2, l3⟩ := Rel?_sat (n := n) v s hv.2 hs (by omega)
    simp only at l1 l2 l3
    simp [Rel?, e, Val.loans]; exact ⟨l1, by omega, by omega⟩
  | n + 1, .v_mborrow l v, s, hv, hs, h => by
    simp at h
    obtain ⟨⟨r, o, _⟩, e, l1, l2, l3⟩ := Ts?_put (n := n) l v s hv hs (by have := v.loans_le; omega)
    simp only at l1 l2 l3
    simp [Rel?, e, Val.loans]; exact ⟨l1, by omega, by omega⟩
  | n + 1, .v_cons a b, s, hv, hs, h => by
    simp at h
    obtain ⟨⟨r, _⟩, e, l1, l2, l3⟩ := Rel?_sat (n := n) a s hv.1 hs (by omega)
    simp only at l1 l2 l3
    obtain ⟨⟨q, _⟩, e2, m1, m2, m3⟩ := Rel?_sat (n := n) b r hv.2 l1 (by omega)
    simp only at m1 m2 m3
    simp [Rel?, e, e2, Val.loans]; exact ⟨m1, by omega, by omega⟩

/-- Ending a loan gives a smaller state with fewer loans, or a fault. -/
def Eres.Post (s : St) : Eres → Prop
  | .e_ok s' => s'.WF ∧ sizeOf s' ≤ sizeOf s ∧ s'.loans + 1 ≤ s.loans
  | .e_flt _ => True

theorem End_loan?_sat {n} (l : Num) (s : St) (hs : s.WF) (h : 2 * sizeOf l + sizeOf s + 4 ≤ n) :
    Sat (End_loan? n l s) fun r => r.1.Post s := by
  fuel n
  obtain ⟨⟨s1, o, _⟩, e, l1, l2⟩ := Ts?_sat (n := n) (.op_take l) s trivial hs (by simp; omega)
  simp only at l1 l2
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases o with
  | ot_val v =>
    obtain ⟨hv, h1, h2⟩ := l2
    obtain ⟨⟨s2, o, _⟩, e2, m1, m2, m3⟩ := Ts?_put (n := n) l v s1 hv l1 (by omega)
    simp only at m1 m2 m3
    rw [End_loan?]; simp [e, End_loan_k?, e2]; exact ⟨m1, by omega, by omega⟩
  | _ => rw [End_loan?]; simp [e, End_loan_k?, Eres.Post]
theorem End_shared_loan?_sat {n} (l : Num) (s : St) (hs : s.WF)
    (h : 2 * sizeOf l + sizeOf s + 4 ≤ n) :
    Sat (End_shared_loan? n l s) fun r => r.1.Post s := by
  fuel n
  obtain ⟨⟨s1, o, _⟩, e, l1, l2⟩ := Ts?_sat (n := n) (.op_unwrap l) s trivial hs (by simp; omega)
  simp only at l1 l2
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  cases o with
  | ot_ls ls =>
    obtain ⟨h1, h2⟩ := l2
    obtain ⟨⟨s2, o, _⟩, e2, m1, m2⟩ := Ts?_sat (n := n) (.op_kill ls) s1 trivial l1 (by simp; omega)
    simp only at m1 m2
    have m2 : sizeOf s2 ≤ sizeOf s1 ∧ s2.loans ≤ s1.loans := by cases o <;> exact m2
    rw [End_shared_loan?]; simp [e, End_shared_loan_k?, e2]; exact ⟨m1, by omega, by omega⟩
  | _ => rw [End_shared_loan?]; simp [e, End_shared_loan_k?, Eres.Post]

end LambdaHoare.Rust.Llbc
