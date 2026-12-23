import LambdaHoareRust.Total.Access

/-!
Totality of the interpreter's places, accesses, writes, operands and rvalues (R1c). Untrusted:
kernel-checked.
-/

set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LambdaHoare.Rust.Llbc

theorem Strip?_sat : ∀ {n} (v : Val), v.WF → sizeOf v ≤ n →
    Sat (Strip? n v) fun r => r.1.WF ∧ (v.IsList → r.1.IsList) ∧ sizeOf r.1 ≤ sizeOf v
  | 0, v, _, h => absurd h (by have := v.size_pos; omega)
  | n + 1, .v_bot, _, _ => by simp [Strip?, Val.WF]
  | n + 1, .v_bool _, _, _ => by simp [Strip?, Val.WF]
  | n + 1, .v_int _ _, hv, _ => by simp [Strip?]; exact hv
  | n + 1, .v_nil, _, _ => by simp [Strip?, Val.WF]
  | n + 1, .v_mloan _, _, _ => by simp [Strip?, Val.WF]
  | n + 1, .v_sborrow _ _, _, _ => by simp [Strip?, Val.WF]
  | n + 1, .v_adt _ v, hv, h => by
    obtain ⟨⟨w, _⟩, e, l1, l2, l3⟩ := Strip?_sat (n := n) v hv (by simp at h; omega)
    simp [Strip?, e, Val.IsList] at l1 l2 l3 ⊢; exact ⟨l1, by omega⟩
  | n + 1, .v_box v, hv, h => by
    obtain ⟨⟨w, _⟩, e, l1, l2, l3⟩ := Strip?_sat (n := n) v hv (by simp at h; omega)
    simp [Strip?, e, Val.IsList] at l1 l2 l3 ⊢; exact ⟨l1, by omega⟩
  | n + 1, .v_mborrow _ v, hv, h => by
    obtain ⟨⟨w, _⟩, e, l1, l2, l3⟩ := Strip?_sat (n := n) v hv (by simp at h; omega)
    simp [Strip?, e, Val.IsList] at l1 l2 l3 ⊢; exact ⟨l1, by omega⟩
  | n + 1, .v_sloan _ v, hv, h => by
    obtain ⟨⟨w, _⟩, e, l1, l2, l3⟩ := Strip?_sat (n := n) v hv.2 (by simp at h; omega)
    simp [Strip?, e, Val.IsList] at l1 l2 l3 ⊢; exact ⟨l1, by omega⟩
  | n + 1, .v_array v, hv, h => by
    obtain ⟨⟨w, _⟩, e, l1, l2, l3⟩ := Strip?_sat (n := n) v hv.1 (by simp at h; omega)
    have l2 := l2 hv.2
    simp [Strip?, e, Val.IsList] at l1 l2 l3 ⊢; exact ⟨⟨l1, l2⟩, by omega⟩
  | n + 1, .v_cons a b, hv, h => by
    simp at h
    have ha := a.size_pos; have hb := b.size_pos
    obtain ⟨⟨w, _⟩, e, l1, -, l3⟩ := Strip?_sat (n := n) a hv.1 (by omega)
    obtain ⟨⟨u, _⟩, e2, m1, m2, m3⟩ := Strip?_sat (n := n) b hv.2 (by omega)
    simp [Strip?, e, e2, Val.IsList] at l1 l3 m1 m2 m3 ⊢; exact ⟨⟨l1, m1⟩, m2, by omega⟩

theorem Vlen?_sat : ∀ {n} (v : Val), v.IsList → sizeOf v ≤ n →
    Sat (Vlen? n v) fun r => r.1.toNat ≤ sizeOf v
  | 0, v, _, h => absurd h (by have := v.size_pos; omega)
  | n + 1, .v_nil, _, _ => by simp [Vlen?, Num.toNat]
  | n + 1, .v_cons a b, hv, h => by
    obtain ⟨⟨k, _⟩, e, l⟩ := Vlen?_sat (n := n) b hv (by simp at h; omega)
    simp [Vlen?, e, Num.toNat] at l ⊢; omega

/-- A value that was read: well formed, of size at most `k`. -/
def Vres.Post (k : Nat) : Vres → Prop
  | .vr_ok v => v.WF ∧ sizeOf v ≤ k
  | .vr_flt _ => True
theorem Vres.Post.mono {r : Vres} {a b : Nat} (h : r.Post a) (hab : a ≤ b) : r.Post b := by
  cases r with
  | vr_ok v => exact ⟨h.1, by have := h.2; omega⟩
  | vr_flt _ => trivial

theorem Vrk?_sat {n} (v : Val) (s : Vst) (k : Nat) (hv : v.WF) (hk : sizeOf v ≤ k) (h : 1 ≤ n) :
    Sat (Vrk? n v s) fun r => r.1.Post k := by
  fuel n; cases s <;> simp [Vrk?, Vres.Post]; exact ⟨hv, hk⟩

/-- Reading a place that is not a pointer's metadata. -/
theorem Rdloc?_shr {n} (s : St) (l : Num) (r : Rpath) (hs : s.WF)
    (h : sizeOf s + sizeOf l + sizeOf r + 30 ≤ n) :
    Sat (Rdloc? n s (.lc_shr l r)) fun x => x.1.Post (sizeOf s) := by
  fuel n
  obtain ⟨⟨s1, o, _⟩, e, l1, l2⟩ := Ts?_sat (n := n) (.op_find l) s trivial hs (by simp; omega)
  simp only at l1 l2
  have key : Sat (Shk? n o r) fun x => x.1.Post (sizeOf s) := by
    fuel n
    cases o with
    | ot_val v =>
      obtain ⟨hv, h1, -, -⟩ := l2
      obtain ⟨⟨w, st, _⟩, e1, m1, m2, -⟩ := Vat?_sat (n := n) v r hv (by omega)
      simp only at m1 m2
      obtain ⟨⟨x, _⟩, e2, m3⟩ := Vrk?_sat (n := n) w st (sizeOf s) m1 (by omega) (by omega)
      simp [Shk?, e1, e2]; exact m3
    | _ => simp [Shk?, Vres.Post]
  obtain ⟨⟨x, _⟩, e2, m⟩ := key
  simp [Rdloc?, e, e2]; exact m

theorem Lenk?_sat {n} (r : Vres) (k : Nat) (hr : r.Post k) (h : 2 * k + 200 ≤ n) :
    Sat (Lenk? n r) fun x => x.1.Post 300 := by
  fuel n
  cases r with
  | vr_flt _ => simp [Lenk?, Vres.Post]
  | vr_ok v =>
    obtain ⟨⟨w, _⟩, e, l1, l2, l3⟩ := Strip?_sat (n := n) v hr.1 (by have := hr.2; omega)
    simp only at l1 l2 l3
    have hk := hr.2
    have key : Sat (Len2? n w) fun x => x.1.Post 300 := by
      fuel n
      obtain ⟨p, ek⟩ := Kind?_eq (n := n) w (by omega)
      by_cases h1 : w.kd = .kd_array
      · cases w <;> simp [Val.kd] at h1; rename_i es _
        simp at l3
        obtain ⟨⟨m, _⟩, e1, m1⟩ := Vlen?_sat (n := n) es l1.2 (by omega)
        obtain ⟨⟨w, _⟩, e2, m2⟩ := W64?_sat (n := n) (by omega)
        simp at m1 m2
        obtain ⟨⟨b, _⟩, e3, m3⟩ := N2b?_sat (n := n) w m (by omega)
        simp at m3
        have := b.size
        simp [Len2?, e1, e2, e3, Vres.Post, Val.WF, Ity.width]; omega
      · obtain ⟨⟨q⟩, e1, -⟩ := Kne?_sat (n := n) w.kd .kd_array h1 (by omega)
        cases w <;> simp only [Val.kd, not_true] at h1 e1 ek <;> simp [Len2?, ek, e1, Vres.Post]
    obtain ⟨⟨x, _⟩, e2, m⟩ := key
    simp [Lenk?, e, e2]; exact m

theorem Rdloc?_sat : ∀ {n} (s : St) (x : Loc), s.WF → 3 * sizeOf s + sizeOf x + 1000 ≤ n →
    Sat (Rdloc? n s x) fun r => r.1.Post (sizeOf s + 300)
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, s, .lc_shr l r, hs, h => by
    exact (Rdloc?_shr (n := n + 1) s l r hs (by simp at h; omega)).imp fun _ h => h.mono (by omega)
  | n + 1, s, .lc_blk _, _, _ => by cases s; simp [Rdloc?, Vres.Post]
  | n + 1, s, .lc_stuck, _, _ => by cases s; simp [Rdloc?, Vres.Post]
  | n + 1, .st_mk .fr_nil k t, .lc_own l r, _, _ => by simp [Rdloc?, Vres.Post]
  | n + 1, .st_mk (.fr_cons f fs) k t, .lc_own l r, hs, h => by
    simp at h
    obtain ⟨⟨w, st, _⟩, e1, m1, m2, -⟩ := Vatn?_sat (n := n) f l r hs.1 (by omega)
    simp only at m1 m2
    obtain ⟨⟨x, _⟩, e2, m3⟩ := Vrk?_sat (n := n) w st (sizeOf (St.st_mk (.fr_cons f fs) k t) + 300) m1 (by simp; omega) (by omega)
    simp [Rdloc?, e1, e2]; simpa using m3
  | n + 1, s, .lc_meta x, hs, h => by
    simp at h
    obtain ⟨⟨r, _⟩, e, l⟩ := Rdloc?_sat (n := n) s x hs (by omega)
    simp only at l
    have key : Sat (Metak? n s r) fun x => x.1.Post 300 := by
      fuel n
      cases r with
      | vr_flt _ => simp [Metak?, Vres.Post]
      | vr_ok v =>
        have hk := l.2
        obtain ⟨⟨w, _⟩, e1, l1, -, l3⟩ := Strip?_sat (n := n) v l.1 (by omega)
        simp only at l1 l3
        have key : Sat (Meta2? n s w) fun x => x.1.Post 300 := by
          fuel n
          obtain ⟨p, ek⟩ := Kind?_eq (n := n) w (by omega)
          by_cases h1 : w.kd = .kd_sborrow
          · cases w <;> simp [Val.kd] at h1; rename_i l r _
            simp at l3
            obtain ⟨⟨q, _⟩, e2, m⟩ := Rdloc?_shr (n := n) s l r hs (by omega)
            obtain ⟨⟨u, _⟩, e3, m3⟩ := Lenk?_sat (n := n) q (sizeOf s) m (by omega)
            simp [Meta2?, e2, e3]; exact m3
          by_cases h2 : w.kd = .kd_mborrow
          · cases w <;> simp [Val.kd] at h2; rename_i l r _
            simp at l3
            obtain ⟨⟨u, _⟩, e3, m3⟩ := Lenk?_sat (n := n) (.vr_ok r) (sizeOf s + 300) ⟨l1, by omega⟩ (by omega)
            simp [Meta2?, e3]; exact m3
          obtain ⟨⟨q⟩, e2, -⟩ := Kout2?_sat (n := n) w.kd .kd_sborrow .kd_mborrow h1 h2 (by omega)
          cases w <;> simp only [Val.kd, not_true] at h1 h2 e2 ek <;> simp [Meta2?, ek, e2, Vres.Post]
        obtain ⟨⟨x, _⟩, e2, m⟩ := key
        simp [Metak?, e1, e2]; exact m
    obtain ⟨⟨u, _⟩, e2, m⟩ := key
    simp [Rdloc?, e, e2]; exact m.mono (by omega)

theorem Rpsnoc?_sat : ∀ {n} (r : Rpath) (p : Pstep), sizeOf r ≤ n →
    Sat (Rpsnoc? n r p) fun x => sizeOf x.1 = sizeOf r + sizeOf p + 1
  | 0, r, _, h => absurd h (by have := r.size_pos; omega)
  | n + 1, .rp_nil, p, _ => by simp [Rpsnoc?] <;> omega
  | n + 1, .rp_cons q r, p, h => by
    obtain ⟨⟨u, _⟩, e, l⟩ := Rpsnoc?_sat (n := n) r p (by simp at h; omega)
    simp [Rpsnoc?, e] at l ⊢; omega
theorem Loc.size_pos (x : Loc) : 1 ≤ sizeOf x := by cases x <;> simp <;> omega
theorem Lext?_sat {n} (x : Loc) (p : Pstep) (h : sizeOf x + 1 ≤ n) :
    Sat (Lext? n x p) fun y => sizeOf y.1 ≤ sizeOf x + sizeOf p + 1 := by
  have := x.size_pos
  fuel n
  cases x with
  | lc_own k r =>
    obtain ⟨⟨u, _⟩, e, l⟩ := Rpsnoc?_sat (n := n) r p (by simp at h; omega)
    simp [Lext?, e] at l ⊢; omega
  | lc_shr k r =>
    obtain ⟨⟨u, _⟩, e, l⟩ := Rpsnoc?_sat (n := n) r p (by simp at h; omega)
    simp [Lext?, e] at l ⊢; omega
  | _ => simp [Lext?] <;> omega

theorem Dstep?_sat : ∀ {n} (x : Loc) (v : Val) (s : Vst) (k : Nat), sizeOf v ≤ k → s.Le k →
    sizeOf x + sizeOf v + 20 ≤ n →
    Sat (Dstep? n x v s) fun y => sizeOf y.1 ≤ sizeOf x + 5 ∨ sizeOf y.1 ≤ k
  | 0, _, _, _, _, _, _, h => absurd h (by omega)
  | n + 1, x, v, .vs_blk l, k, _, hl, _ => by
    simp only [Vst.Le] at hl; simp [Dstep?]; omega
  | n + 1, x, v, .vs_stuck, k, _, _, _ => by simp [Dstep?] <;> omega
  | n + 1, x, v, .vs_ok, k, hk, _, h => by
    obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
    by_cases h1 : v.kd = .kd_mborrow
    · cases v <;> simp [Val.kd] at h1; rename_i l v
      obtain ⟨⟨y, _⟩, e, l⟩ := Lext?_sat (n := n) x .sp_deref (by omega)
      simp [Dstep?, e] at l ⊢; omega
    by_cases h2 : v.kd = .kd_box
    · cases v <;> simp [Val.kd] at h2; rename_i v
      obtain ⟨⟨y, _⟩, e, l⟩ := Lext?_sat (n := n) x .sp_deref (by omega)
      simp [Dstep?, e] at l ⊢; omega
    by_cases h3 : v.kd = .kd_sborrow
    · cases v <;> simp [Val.kd] at h3; simp [Dstep?] at hk ⊢; omega
    by_cases h4 : v.kd = .kd_sloan
    · cases v <;> simp [Val.kd] at h4; rename_i ls v
      simp at hk h
      obtain ⟨⟨y, _⟩, e, l⟩ := Dstep?_sat (n := n) x v .vs_ok k (by omega) trivial (by omega)
      simp [Dstep?, e] at l ⊢; omega
    obtain ⟨⟨q⟩, e1, -⟩ := Kout4?_sat (n := n) v.kd .kd_mborrow .kd_box .kd_sborrow .kd_sloan h1 h2 h3 h4 (by omega)
    cases v <;> simp only [Val.kd, not_true] at h1 h2 h3 h4 e1 ek <;> simp [Dstep?, ek, e1] <;> omega

theorem Dshr?_sat {n} (l : Num) (r : Rpath) (v : Vres) (k : Nat) (hv : v.Post k)
    (h : sizeOf r + k + 30 ≤ n) :
    Sat (Dshr? n l r v) fun y => sizeOf y.1 ≤ sizeOf l + sizeOf r + 6 ∨ sizeOf y.1 ≤ k := by
  fuel n
  cases v with
  | vr_flt _ => simp [Dshr?] <;> omega
  | vr_ok v =>
    have hk := hv.2
    obtain ⟨⟨w, _⟩, e1, l1, -, l3⟩ := Strip?_sat (n := n) v hv.1 (by omega)
    simp only at l1 l3
    have key : Sat (Dshr2? n l r w) fun y => sizeOf y.1 ≤ sizeOf l + sizeOf r + 6 ∨ sizeOf y.1 ≤ k := by
      fuel n
      obtain ⟨p, ek⟩ := Kind?_eq (n := n) w (by omega)
      obtain ⟨⟨u, _⟩, e, l⟩ := Rpsnoc?_sat (n := n) r .sp_deref (by omega)
      simp at l
      by_cases h1 : w.kd = .kd_sborrow
      · cases w <;> simp [Val.kd] at h1; simp [Dshr2?] at l3 ⊢; omega
      by_cases h2 : w.kd = .kd_box
      · cases w <;> simp [Val.kd] at h2; simp [Dshr2?, e]; omega
      by_cases h3 : w.kd = .kd_mborrow
      · cases w <;> simp [Val.kd] at h3; simp [Dshr2?, e]; omega
      obtain ⟨⟨q⟩, e1, -⟩ := Kout3?_sat (n := n) w.kd .kd_sborrow .kd_box .kd_mborrow h1 h2 h3 (by omega)
      cases w <;> simp only [Val.kd, not_true] at h1 h2 h3 e1 ek <;> simp [Dshr2?, ek, e1] <;> omega
    obtain ⟨⟨y, _⟩, e2, m⟩ := key
    simp [Dshr?, e1, e2]; exact m

theorem Lderef?_sat {n} (s : St) (x : Loc) (hs : s.WF) (h : 3 * sizeOf s + sizeOf x + 100 ≤ n) :
    Sat (Lderef? n s x) fun y => sizeOf y.1 ≤ sizeOf x + 6 ∨ sizeOf y.1 ≤ sizeOf s := by
  fuel n
  cases x with
  | lc_own l r =>
    cases s with | st_mk f k t =>
    cases f with
    | fr_nil => simp [Lderef?] <;> omega
    | fr_cons f fs =>
      simp at h
      obtain ⟨⟨w, st, _⟩, e1, m1, m2, m3⟩ := Vatn?_sat (n := n) f l r hs.1 (by omega)
      simp only at m1 m2 m3
      obtain ⟨⟨y, _⟩, e2, m⟩ := Dstep?_sat (n := n) (.lc_own l r) w st (sizeOf f) m2 m3 (by simp; omega)
      simp [Lderef?, e1, e2] at m ⊢; omega
  | lc_shr l r =>
    simp at h
    obtain ⟨⟨q, _⟩, e1, m1⟩ := Rdloc?_shr (n := n) s l r hs (by omega)
    obtain ⟨⟨y, _⟩, e2, m⟩ := Dshr?_sat (n := n) l r q (sizeOf s) m1 (by omega)
    simp [Lderef?, e1, e2] at m ⊢; omega
  | lc_meta x => cases s; simp [Lderef?] <;> omega
  | lc_blk x => cases s; simp [Lderef?] <;> omega
  | lc_stuck => cases s; simp [Lderef?]

theorem Lidx?_sat {n} (s : St) (k : Num) (x : Loc) (hs : s.WF)
    (h : 5 * sizeOf s + sizeOf k + sizeOf x + 1010 ≤ n) :
    Sat (Lidx? n s k x) fun y => sizeOf y.1 ≤ sizeOf x + 290 := by
  fuel n
  obtain ⟨⟨q, _⟩, e0, m0⟩ := Rdloc?_sat (n := n) s (.lc_own k .rp_nil) hs (by simp; omega)
  have key : Sat (Lidk? n q x) fun y => sizeOf y.1 ≤ sizeOf x + 290 := by
    fuel n
    cases q with
    | vr_flt _ => simp [Lidk?] <;> omega
    | vr_ok v =>
      have hk := m0.2
      try simp only at hk
      obtain ⟨⟨w, _⟩, e1, l1, -, l3⟩ := Strip?_sat (n := n) v m0.1 (by omega)
      simp only at l1 l3
      have key : Sat (Lidv? n w x) fun y => sizeOf y.1 ≤ sizeOf x + 290 := by
        fuel n
        obtain ⟨p, ek⟩ := Kind?_eq (n := n) w (by omega)
        by_cases h1 : w.kd = .kd_int
        · cases w <;> simp [Val.kd] at h1; rename_i t b _
          have := t.width_le; have := b.size
          simp only [Val.WF] at l1
          obtain ⟨⟨y, _⟩, e, l⟩ := Lext?_sat (n := n) x (.sp_index b) (by omega)
          simp [Lidv?, e] at l ⊢; omega
        obtain ⟨⟨q⟩, e2, -⟩ := Kne?_sat (n := n) w.kd .kd_int h1 (by omega)
        cases w <;> simp only [Val.kd, not_true] at h1 e2 ek <;> simp [Lidv?, ek, e2] <;> omega
      obtain ⟨⟨y, _⟩, e2, m⟩ := key
      simp [Lidk?, e1, e2]; exact m
  obtain ⟨⟨y, _⟩, e2, m⟩ := key
  simp [Lidx?, e0, e2]; exact m

theorem Place.size_pos (x : Place) : 1 ≤ sizeOf x := by cases x <;> simp <;> omega
theorem Locate?_sat : ∀ {n} (s : St) (p : Place), s.WF →
    6 * sizeOf s + 310 * sizeOf p + 1100 ≤ n →
    Sat (Locate? n s p) fun x => sizeOf x.1 ≤ sizeOf s + 300 * sizeOf p
  | 0, _, _, _, h => absurd h (by omega)
  | n + 1, s, .pl_local k, hs, h => by simp [Locate?]; omega
  | n + 1, s, .pl_deref p, hs, h => by
    simp at h
    obtain ⟨⟨y, _⟩, e1, l1⟩ := Locate?_sat (n := n) s p hs (by omega)
    simp only at l1
    obtain ⟨⟨x, _⟩, e2, l2⟩ := Lderef?_sat (n := n) s y hs (by omega)
    simp [Locate?, e1, e2] at l2 ⊢; omega
  | n + 1, s, .pl_field p v f, hs, h => by
    simp at h
    obtain ⟨⟨y, _⟩, e1, l1⟩ := Locate?_sat (n := n) s p hs (by omega)
    simp only at l1
    obtain ⟨⟨x, _⟩, e2, l2⟩ := Lext?_sat (n := n) y (.sp_field v f) (by omega)
    simp [Locate?, e1, e2] at l2 ⊢; omega
  | n + 1, s, .pl_index p k, hs, h => by
    simp at h
    obtain ⟨⟨y, _⟩, e1, l1⟩ := Locate?_sat (n := n) s p hs (by omega)
    simp only at l1
    obtain ⟨⟨x, _⟩, e2, l2⟩ := Lidx?_sat (n := n) s k y hs (by omega)
    simp [Locate?, e1, e2] at l2 ⊢; omega
  | n + 1, s, .pl_meta p, hs, h => by
    simp at h
    obtain ⟨⟨y, _⟩, e1, l1⟩ := Locate?_sat (n := n) s p hs (by omega)
    simp only at l1
    have key : Sat (Lmeta? n y) fun x => sizeOf x.1 ≤ sizeOf y + 1 := by
      fuel n; cases y <;> simp [Lmeta?] <;> omega
    obtain ⟨⟨x, _⟩, e2, l2⟩ := key
    simp [Locate?, e1, e2] at l2 ⊢; omega

/-- An access's result: a state no larger, and a location bounded by the state and the place. -/
def Ares2.Post (a k : Nat) : Ares2 → Prop
  | .ac_ok s x => s.WF ∧ sizeOf s ≤ a ∧ sizeOf x ≤ a + 300 * k
  | .ac_flt _ => True
theorem Ares2.Post.mono {r : Ares2} {a b k : Nat} (h : r.Post a k) (hab : a ≤ b) : r.Post b k := by
  cases r with
  | ac_ok s x => exact ⟨h.1, by have := h.2; omega, by have := h.2; omega⟩
  | ac_flt _ => trivial

/-- An access ends: each loan it ends leaves fewer loans in the state. -/
theorem Acc?_sat {n} (m : Mode) (p : Place) (s : St) (hs : s.WF)
    (h : 4 * s.loans + 7 * sizeOf s + 700 * sizeOf p + 1200 ≤ n) :
    Sat (Acc? n m p s) fun r => r.1.Post (sizeOf s) (sizeOf p) := by
  fuel n
  obtain ⟨⟨x, _⟩, e1, l1⟩ := Locate?_sat (n := n) s p hs (by omega)
  simp only at l1
  have again : ∀ {n'} (r : Eres), r.Post s → n ≤ n' + 2 →
      Sat (Acce? n' m p r) fun r => r.1.Post (sizeOf s) (sizeOf p) := by
    intro n' r hr hn
    fuel n'
    cases r with
    | e_flt _ => simp [Acce?, Ares2.Post]
    | e_ok s' =>
      obtain ⟨h1, h2, h3⟩ := hr
      obtain ⟨⟨a, _⟩, e, l⟩ := Acc?_sat (n := n') m p s' h1 (by omega)
      simp [Acce?, e]; exact l.mono h2
  have key : Sat (Acck? n m p s x) fun r => r.1.Post (sizeOf s) (sizeOf p) := by
    fuel n
    cases x with
    | lc_stuck => cases s; cases m <;> simp [Acck?, Ares2.Post]
    | lc_blk l =>
      simp at l1
      obtain ⟨⟨r, _⟩, e2, l2⟩ := End_loan?_sat (n := n) l s hs (by omega)
      obtain ⟨⟨a, _⟩, e3, l3⟩ := again (n' := n) r l2 (by omega)
      simp [Acck?, e2, e3]; exact l3
    | lc_shr l r => cases s; cases m <;> simp [Acck?, Ares2.Post]; exact ⟨hs, by simpa using l1⟩
    | lc_meta x => cases s; cases m <;> simp [Acck?, Ares2.Post]; exact ⟨hs, by simpa using l1⟩
    | lc_own l r =>
      cases s with | st_mk f k t =>
      have l1' := l1
      simp at l1
      have ob : Sat (Obstf? n m f l r) fun o => o.1.Le (sizeOf f) := by
        fuel n
        cases f with
        | fr_nil => simp [Obstf?, Obs.Le]
        | fr_cons f fs =>
          obtain ⟨⟨o, _⟩, e, l⟩ := Obstn?_sat (n := n) m f l r hs.1 (by simp at h l1; omega)
          simp [Obstf?, e]; exact l.mono (b := 1 + sizeOf f + sizeOf fs) (by omega)
      obtain ⟨⟨o, _⟩, e2, l2⟩ := ob
      have key : Sat (Acco? n m p (.st_mk f k t) (.lc_own l r) o)
          fun r => r.1.Post (sizeOf (St.st_mk f k t)) (sizeOf p) := by
        fuel n
        cases o with
        | ob_none => simp [Acco?, Ares2.Post]; exact ⟨hs, by simpa using l1⟩
        | ob_ml j =>
          simp only [Obs.Le] at l2
          obtain ⟨⟨r, _⟩, e2, l2⟩ := End_loan?_sat (n := n) j _ hs (by simp at h ⊢; omega)
          obtain ⟨⟨a, _⟩, e3, l3⟩ := again (n' := n) r l2 (by omega)
          simp [Acco?, e2, e3]; simpa using l3
        | ob_sl j =>
          simp only [Obs.Le] at l2
          obtain ⟨⟨r, _⟩, e2, l2⟩ := End_shared_loan?_sat (n := n) j _ hs (by simp at h ⊢; omega)
          obtain ⟨⟨a, _⟩, e3, l3⟩ := again (n' := n) r l2 (by omega)
          simp [Acco?, e2, e3]; simpa using l3
      obtain ⟨⟨a, _⟩, e3, l3⟩ := key
      cases m <;> simp [Acck?, e2, e3] <;> simpa using l3
  obtain ⟨⟨a, _⟩, e2, l2⟩ := key
  simp [Acc?, e1, e2]; exact l2
termination_by s.loans
decreasing_by omega

/-- Replacing a value at a location: the new state and the old value together are bounded. -/
def Sres.Post (k : Nat) : Sres → Prop
  | .sr_ok s v => s.WF ∧ v.WF ∧ sizeOf s + sizeOf v ≤ k
  | .sr_flt _ => True
theorem Setloc?_sat {n} (s : St) (x : Loc) (v : Val) (hs : s.WF) (hv : v.WF)
    (h : sizeOf s + sizeOf x + 30 ≤ n) :
    Sat (Setloc? n s x v) fun r => r.1.Post (sizeOf s + sizeOf v + 1) := by
  fuel n
  cases x with
  | lc_own l r =>
    cases s with | st_mk f k t =>
    cases f with
    | fr_nil => simp [Setloc?, Sres.Post]
    | fr_cons f fs =>
      simp at h
      obtain ⟨⟨w, o, b, _⟩, e1, ⟨m1, m2, m3⟩, -⟩ := Vsetn?_sat (n := n) f l r v hs.1 hv (by omega)
      simp only at m1 m2 m3
      have key : Sat (Setk? n b (.st_mk (.fr_cons w fs) k t) o)
          fun r => r.1.Post (sizeOf (St.st_mk (.fr_cons f fs) k t) + sizeOf v + 1) := by
        fuel n
        cases b <;> simp [Setk?, Sres.Post]
        exact ⟨⟨m1, hs.2⟩, m2, by omega⟩
      obtain ⟨⟨q, _⟩, e2, m⟩ := key
      simp [Setloc?, e1, e2]; simpa using m
  | _ => cases s; simp [Setloc?, Sres.Post]

/-- A write's outcome: a state no larger than the old one and the value, or a fault. -/
def Outcome.WPost (k : Nat) : Outcome → Prop
  | .o_ok s => s.WF ∧ sizeOf s ≤ k
  | .o_fault _ => True
  | _ => False
theorem Write?_sat {n} (p : Place) (v : Val) (s : St) (hs : s.WF) (hv : v.WF)
    (h : 11 * sizeOf s + 700 * sizeOf p + 2 * sizeOf v + 1300 ≤ n) :
    Sat (Write? n p v s) fun o => o.1.WPost (sizeOf s + sizeOf v + 1) := by
  have hl := s.loans_le
  fuel n
  obtain ⟨⟨a, _⟩, e1, l1⟩ := Acc?_sat (n := n) .m_wr p s hs (by omega)
  have key : Sat (Wrk? n v a) fun o => o.1.WPost (sizeOf s + sizeOf v + 1) := by
    fuel n
    cases a with
    | ac_flt _ => simp [Wrk?, Outcome.WPost]
    | ac_ok s1 x =>
      obtain ⟨h1, h2, h3⟩ := l1
      obtain ⟨⟨r, _⟩, e2, l2⟩ := Setloc?_sat (n := n) s1 x v h1 hv (by omega)
      have key : Sat (Wrv? n r) fun o => o.1.WPost (sizeOf s + sizeOf v + 1) := by
        fuel n
        cases r with
        | sr_flt _ => simp [Wrv?, Outcome.WPost]
        | sr_ok s2 o =>
          obtain ⟨g1, g2, g3⟩ := l2
          obtain ⟨⟨s3, _⟩, e3, m1, m2, -⟩ := Rel?_sat (n := n) o s2 g2 g1 (by omega)
          simp [Wrv?, e3, Outcome.WPost] at m1 m2 ⊢; exact ⟨m1, by omega⟩
      obtain ⟨⟨o, _⟩, e3, m⟩ := key
      simp [Wrk?, e2, e3]; exact m
  obtain ⟨⟨o, _⟩, e2, m⟩ := key
  simp [Write?, e1, e2]; exact m

/-- An operand's or rvalue's result: a state of size at most `a`, a value of size at most `b`. -/
def Res.Post (a b : Nat) : Res → Prop
  | .rs_ok s v => s.WF ∧ v.WF ∧ sizeOf s ≤ a ∧ sizeOf v ≤ b
  | .rs_flt _ => True
theorem Res.Post.mono {r : Res} {a b a' b' : Nat} (h : r.Post a b) (ha : a ≤ a') (hb : b ≤ b') :
    r.Post a' b' := by
  cases r with
  | rs_ok s v => exact ⟨h.1, h.2.1, by have := h.2.2; omega, by have := h.2.2; omega⟩
  | rs_flt _ => trivial

/-- The constants of an operand are well formed. -/
def Operand.WF : Operand → Prop
  | .op_const v => v.WF
  | _ => True

theorem Eval_op?_sat {n} (o : Operand) (s : St) (ho : o.WF) (hs : s.WF)
    (h : 11 * sizeOf s + 1000 * sizeOf o + 1500 ≤ n) :
    Sat (Eval_op? n o s) fun r => r.1.Post (sizeOf s + 1) (sizeOf s + sizeOf o + 300) := by
  have hl := s.loans_le
  fuel n
  have copy : ∀ (p : Place) (a : Ares2), a.Post (sizeOf s) (sizeOf p) → sizeOf p < sizeOf o →
      Sat (Copyk? n a) fun r => r.1.Post (sizeOf s + 1) (sizeOf s + sizeOf o + 300) := by
    intro p a ha hp
    fuel n
    cases a with
    | ac_flt _ => simp [Copyk?, Res.Post]
    | ac_ok s1 x =>
      obtain ⟨h1, h2, h3⟩ := ha
      obtain ⟨⟨v, _⟩, e2, l2⟩ := Rdloc?_sat (n := n) s1 x h1 (by omega)
      have key : Sat (Copyv? n s1 v) fun r => r.1.Post (sizeOf s + 1) (sizeOf s + sizeOf o + 300) := by
        fuel n
        cases v with
        | vr_flt _ => rw [Copyv?.eq_def]; simp [Res.Post]
        | vr_ok v =>
          have hv := l2.2
          try simp only at hv
          obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
          by_cases hb : v.kd = .kd_bot
          · cases v <;> simp [Val.kd] at hb
            have en : Kne? n .kd_bot .kd_bot = none := by
              cases e : Kne? n .kd_bot .kd_bot with
              | none => rfl
              | some q =>
                obtain ⟨q⟩ := q
                cases q with | kne_def a b c =>
                cases b; cases c; cases a
            simp only [Val.kd] at ek
            rw [Copyv?.eq_def]; simp [ek, en, Res.Post]
          · obtain ⟨⟨q⟩, e3, -⟩ := Kne?_sat (n := n) v.kd .kd_bot hb (by omega)
            obtain ⟨⟨w, _⟩, e4, m1, -, m3⟩ := Strip?_sat (n := n) v l2.1 (by omega)
            simp only at m1 m3
            cases v <;> simp only [Val.kd, not_true] at hb e3 ek <;>
              (rw [Copyv?.eq_def]; simp [ek, e3, e4, Res.Post]; exact ⟨h1, m1, by omega, by omega⟩)
      obtain ⟨⟨r, _⟩, e3, l3⟩ := key
      simp [Copyk?, e2, e3]; exact l3
  cases o with
  | op_const v => simp [Eval_op?, Res.Post]; exact ⟨hs, ho, by omega⟩
  | op_copy p =>
    obtain ⟨⟨a, _⟩, e1, l1⟩ := Acc?_sat (n := n) .m_rd p s hs (by simp at h; omega)
    obtain ⟨⟨r, _⟩, e2, l2⟩ := copy p a l1 (by simp <;> omega)
    simp [Eval_op?, e1, e2]; simpa using l2
  | op_read p =>
    obtain ⟨⟨a, _⟩, e1, l1⟩ := Acc?_sat (n := n) .m_rd p s hs (by simp at h; omega)
    obtain ⟨⟨r, _⟩, e2, l2⟩ := copy p a l1 (by simp <;> omega)
    simp [Eval_op?, e1, e2]; simpa using l2
  | op_move p =>
    simp at h
    obtain ⟨⟨a, _⟩, e1, l1⟩ := Acc?_sat (n := n) .m_wr p s hs (by omega)
    have key : Sat (Movek? n a) fun r => r.1.Post (sizeOf s + 1) (sizeOf s + 300) := by
      fuel n
      cases a with
      | ac_flt _ => simp [Movek?, Res.Post]
      | ac_ok s1 x =>
        obtain ⟨h1, h2, h3⟩ := l1
        try simp only at h2 h3
        obtain ⟨⟨r, _⟩, e2, l2⟩ := Setloc?_sat (n := n) s1 x .v_bot h1 trivial (by omega)
        have key : Sat (Mvk? n r) fun r => r.1.Post (sizeOf s + 1) (sizeOf s + 300) := by
          fuel n
          cases r with
          | sr_flt _ => simp [Mvk?, Res.Post]
          | sr_ok s2 v =>
            obtain ⟨g1, g2, g3⟩ := l2
            have hp := v.size_pos
            simp at g3
            obtain ⟨p, ek⟩ := Kind?_eq (n := n) v (by omega)
            cases ed : Kne? n v.kd .kd_bot with
            | some q =>
              obtain ⟨q⟩ := q
              have fin : (Res.rs_ok s2 v).Post (sizeOf s + 1) (sizeOf s + 300) :=
                ⟨g1, g2, by omega, by omega⟩
              cases v <;> simp only [Val.kd] at ed ek <;> simp [Mvk?, ek, ed] <;> exact fin
            | none =>
              by_cases hb : v.kd = .kd_bot
              · cases v <;> simp [Val.kd] at hb
                simp only [Val.kd] at ek ed
                simp [Mvk?, ek, ed, Res.Post]
              · obtain ⟨q, e3, -⟩ := Kne?_sat (n := n) v.kd .kd_bot hb (by omega)
                simp [ed] at e3
        obtain ⟨⟨r, _⟩, e3, l3⟩ := key
        simp [Movek?, e2, e3]; exact l3
    obtain ⟨⟨r, _⟩, e2, l2⟩ := key
    simp [Eval_op?, e1, e2]; exact l2.mono (by omega) (by omega)

end LambdaHoare.Rust.Llbc
