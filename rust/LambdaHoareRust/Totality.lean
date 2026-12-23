import LambdaHoareRust.Total.Eval
import LambdaHoareRust.EqFacts
import LambdaHoareRust.ExecFacts

/-!
Totality (R1c). Every well-formed operand, rvalue, place read and write has a derivation
(`eval_operand_total`, `eval_rvalue_total`, `read_place_total`, `write_place_total`), and `exec?`
returns an outcome on every well-formed statement without loops and calls, for every fuel above
`fuelBound` of the statement's depth and the state's size (`exec?_loopfree_total`). So a missing
clause or fault rule is a failed proof here, not a silent gap. Untrusted: kernel-checked.

Well-formedness (integers of their type's width, array bodies that are lists, no value lent to
nobody) is needed: from `strayLender` a drop has no outcome, whatever the fuel (`strayLender_none`).
-/

set_option maxRecDepth 8192
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace LambdaHoare.Rust.Llbc

/-- The constants of an operand list are well formed. -/
def Ops.WF : Ops → Prop
  | .ops_nil => True
  | .ops_cons o os => o.WF ∧ os.WF
/-- The constants of an rvalue are well formed. -/
def Rvalue.WF : Rvalue → Prop
  | .rv_use o | .rv_un _ o | .rv_repeat o _ => o.WF
  | .rv_bin _ o₁ o₂ => o₁.WF ∧ o₂.WF
  | .rv_adt _ os | .rv_array os => os.WF
  | .rv_ref _ _ | .rv_discr _ _ => True

theorem Eval_ops?_sat : ∀ {n} (os : Ops) (s : St) (M : Nat), os.WF → s.WF →
    sizeOf s + sizeOf os ≤ M → 1000 * M + 3 * sizeOf os + 1500 ≤ n →
    Sat (Eval_ops? n os s) fun r => r.1.Post (sizeOf s + sizeOf os) (sizeOf os * (M + 300)) ∧
      ∀ s' v, r.1 = .rs_ok s' v → v.IsList
  | 0, _, _, _, _, _, _, h => absurd h (by omega)
  | n + 1, .ops_nil, s, M, _, hs, hM, h => by
    exact ⟨_, rfl, ⟨hs, trivial, by simp, by simp <;> omega⟩, fun _ _ h => by cases h; trivial⟩
  | n + 1, .ops_cons o os, s, M, ho, hs, hM, h => by
    simp at hM h
    obtain ⟨⟨r, _⟩, e1, l1⟩ := Eval_op?_sat (n := n) o s ho.1 hs (by omega)
    simp only at l1
    have key : Sat (Opsk? n os r) fun r => r.1.Post (sizeOf s + (1 + sizeOf o + sizeOf os))
        ((1 + sizeOf o + sizeOf os) * (M + 300)) ∧ ∀ s' v, r.1 = .rs_ok s' v → v.IsList := by
      fuel n
      cases r with
      | rs_flt _ => simp [Opsk?, Res.Post]
      | rs_ok s1 v =>
        obtain ⟨g1, g2, g3, g4⟩ := l1
        obtain ⟨⟨r2, _⟩, e2, l2, l3⟩ := Eval_ops?_sat (n := n) os s1 M ho.2 g1 (by omega) (by omega)
        simp only at l2 l3
        have key : Sat (Consk? n v r2) fun r => r.1.Post (sizeOf s + (1 + sizeOf o + sizeOf os))
            ((1 + sizeOf o + sizeOf os) * (M + 300)) ∧ ∀ s' v, r.1 = .rs_ok s' v → v.IsList := by
          fuel n
          cases r2 with
          | rs_flt _ => simp [Consk?, Res.Post]
          | rs_ok s2 vs =>
            obtain ⟨m1, m2, m3, m4⟩ := l2
            have hl := l3 _ _ rfl
            have hpos : (1 + sizeOf o + sizeOf os) * (M + 300) =
                (M + 300) + sizeOf o * (M + 300) + sizeOf os * (M + 300) := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
            exact ⟨_, rfl, ⟨m1, ⟨g2, m2⟩, by omega, by rw [hpos]; simp; omega⟩,
              fun _ _ h => by cases h; exact hl⟩
        obtain ⟨⟨r3, _⟩, e3, l4⟩ := key
        simp [Opsk?, e2, e3]; simpa using l4
    obtain ⟨⟨r2, _⟩, e2, l2⟩ := key
    simp [Eval_ops?, e1, e2]; simpa using l2

/-- The largest value an rvalue makes from a state and an rvalue of joint size `M`. -/
def rvSize (M : Nat) : Nat := (M + 400) * (M + 400)
theorem rvSize_eq (M : Nat) : rvSize M = M * M + 800 * M + 160000 := by
  simp only [rvSize, Nat.add_mul, Nat.mul_add]; omega
theorem rvSize_mul {k M : Nat} (h : k ≤ M) : k * (M + 300) + M + 100000 ≤ rvSize M := by
  have := Nat.mul_le_mul_right (M + 300) h
  rw [rvSize_eq]; rw [Nat.mul_add M] at this; omega
theorem rvSize_lin (M : Nat) : 800 * M + 160000 ≤ rvSize M := by rw [rvSize_eq]; omega

theorem Reps?_sat : ∀ {n} (k : Num) (v : Val), v.WF → sizeOf k ≤ n →
    Sat (Reps? n k v) fun r => r.1.WF ∧ r.1.IsList ∧ sizeOf r.1 ≤ sizeOf k * (sizeOf v + 1)
  | 0, k, _, _, h => absurd h (by have := k.size_pos; omega)
  | n + 1, .z, v, hv, _ => by simp [Reps?, Val.WF, Val.IsList]
  | n + 1, .s k, v, hv, h => by
    obtain ⟨⟨r, _⟩, e, l1, l2, l3⟩ := Reps?_sat (n := n) k v hv (by simp at h; omega)
    simp only at l1 l2 l3
    simp [Reps?, e, Val.WF, Val.IsList, Nat.add_mul]; exact ⟨⟨hv, l1⟩, l2, by omega⟩

theorem Bresk?_sat {n} (s : St) (r : Bres) (hs : s.WF) (hr : r.WF) (h : 1 ≤ n) :
    Sat (Bresk? n s r) fun r => r.1.Post (sizeOf s) 300 := by
  fuel n
  cases r with
  | br_flt _ => simp [Bresk?, Res.Post]
  | br_ok v => simp [Bresk?, Res.Post]; exact ⟨hs, hr⟩

theorem Eval_rv?_sat {n} (rv : Rvalue) (s : St) (hr : rv.WF) (hs : s.WF)
    (h : 1010 * (sizeOf s + sizeOf rv) + 2000 ≤ n) :
    Sat (Eval_rv? n rv s) fun r =>
      r.1.Post (3 * (sizeOf s + sizeOf rv) + 10) (rvSize (sizeOf s + sizeOf rv)) := by
  have hl := s.loans_le
  have big := rvSize_lin (sizeOf s + sizeOf rv)
  have big2 : ∀ k, k ≤ sizeOf s + sizeOf rv → _ := fun k hk => rvSize_mul hk
  generalize hG : rvSize (sizeOf s + sizeOf rv) = G at *
  fuel n
  cases rv with
  | rv_use o =>
    simp at h big
    obtain ⟨⟨r, _⟩, e1, l1⟩ := Eval_op?_sat (n := n) o s hr hs (by omega)
    simp [Eval_rv?, e1]; exact l1.mono (by omega) (by omega)
  | rv_un u o =>
    simp at h big
    obtain ⟨⟨r, _⟩, e1, l1⟩ := Eval_op?_sat (n := n) o s hr hs (by omega)
    simp only at l1
    have key : Sat (Unk? n u r) fun r => r.1.Post (sizeOf s + 1) 300 := by
      fuel n
      cases r with
      | rs_flt _ => simp [Unk?, Res.Post]
      | rs_ok s1 v =>
        obtain ⟨g1, g2, g3, g4⟩ := l1
        obtain ⟨⟨b, _⟩, e2, l2⟩ := Unv?_sat (n := n) u v g2 (by omega)
        obtain ⟨⟨r, _⟩, e3, l3⟩ := Bresk?_sat (n := n) s1 b g1 l2 (by omega)
        simp [Unk?, e2, e3]; exact l3.mono g3 (by omega)
    obtain ⟨⟨r, _⟩, e2, l2⟩ := key
    simp [Eval_rv?, e1, e2]; exact l2.mono (by omega) (by omega)
  | rv_bin b o1 o2 =>
    simp at h big
    obtain ⟨⟨r, _⟩, e1, l1⟩ := Eval_op?_sat (n := n) o1 s hr.1 hs (by omega)
    simp only at l1
    have key : Sat (Bink? n b o2 r) fun r => r.1.Post (sizeOf s + 2) 300 := by
      fuel n
      cases r with
      | rs_flt _ => simp [Bink?, Res.Post]
      | rs_ok s1 v =>
        obtain ⟨g1, g2, g3, g4⟩ := l1
        obtain ⟨⟨r, _⟩, e2, l2⟩ := Eval_op?_sat (n := n) o2 s1 hr.2 g1 (by omega)
        simp only at l2
        have key : Sat (Bink2? n b v r) fun r => r.1.Post (sizeOf s + 2) 300 := by
          fuel n
          cases r with
          | rs_flt _ => simp [Bink2?, Res.Post]
          | rs_ok s2 w =>
            obtain ⟨m1, m2, m3, m4⟩ := l2
            obtain ⟨⟨q, _⟩, e3, l3⟩ := Binv?_sat (n := n) b v w g2 m2 (by omega)
            obtain ⟨⟨r, _⟩, e4, l4⟩ := Bresk?_sat (n := n) s2 q m1 l3 (by omega)
            simp [Bink2?, e3, e4]; exact l4.mono (by omega) (by omega)
        obtain ⟨⟨r, _⟩, e3, l3⟩ := key
        simp [Bink?, e2, e3]; exact l3
    obtain ⟨⟨r, _⟩, e2, l2⟩ := key
    simp [Eval_rv?, e1, e2]; exact l2.mono (by omega) (by omega)
  | rv_discr p t =>
    simp at h big
    obtain ⟨⟨a, _⟩, e1, l1⟩ := Acc?_sat (n := n) .m_rd p s hs (by omega)
    simp only at l1
    have key : Sat (Dck? n t a) fun r => r.1.Post (sizeOf s) 300 := by
      fuel n
      cases a with
      | ac_flt _ => simp [Dck?, Res.Post]
      | ac_ok s1 x =>
        obtain ⟨g1, g2, g3⟩ := l1
        obtain ⟨⟨v, _⟩, e2, l2⟩ := Rdloc?_sat (n := n) s1 x g1 (by omega)
        simp only at l2
        have key : Sat (Dck2? n t s1 v) fun r => r.1.Post (sizeOf s) 300 := by
          fuel n
          cases v with
          | vr_flt _ => simp [Dck2?, Res.Post]
          | vr_ok v =>
            have hv := l2.2
            obtain ⟨⟨w, _⟩, e3, m1, -, m3⟩ := Strip?_sat (n := n) v l2.1 (by omega)
            simp only at m1 m3
            have key : Sat (Dck3? n t s1 w) fun r => r.1.Post (sizeOf s) 300 := by
              fuel n
              obtain ⟨p, ek⟩ := Kind?_eq (n := n) w (by omega)
              by_cases h1 : w.kd = .kd_adt
              · cases w <;> simp [Val.kd] at h1; rename_i k _ _
                simp at m3
                have hk := k.size
                have hw := t.width_le
                obtain ⟨⟨w, _⟩, e4, m4⟩ := Ity_w?_sat (n := n) (by omega) t
                simp at m4
                obtain ⟨⟨b, _⟩, e5, m5⟩ := N2b?_sat (n := n) w k (by omega)
                have hb := intOk (m5.trans m4)
                simp [Dck3?, e4, e5, Res.Post]; exact ⟨g1, hb.1, g2, by simpa using hb.2⟩
              · obtain ⟨⟨q⟩, e4, -⟩ := Kne?_sat (n := n) w.kd .kd_adt h1 (by omega)
                cases w <;> simp only [Val.kd, not_true] at h1 e4 ek <;>
                  simp [Dck3?, ek, e4, Res.Post]
            obtain ⟨⟨r, _⟩, e4, l4⟩ := key
            simp [Dck2?, e3, e4]; exact l4
        obtain ⟨⟨r, _⟩, e3, l3⟩ := key
        simp [Dck?, e2, e3]; exact l3
    obtain ⟨⟨r, _⟩, e2, l2⟩ := key
    simp [Eval_rv?, e1, e2]; exact l2.mono (by omega) (by omega)
  | rv_adt k os =>
    have hb := big2 (sizeOf os) (by simp; omega)
    simp at h big hb
    obtain ⟨⟨r, _⟩, e1, l1, -⟩ := Eval_ops?_sat (n := n) os s (sizeOf s + (1 + sizeOf k + sizeOf os)) hr hs (by omega) (by omega)
    simp only at l1
    have key : Sat (Aggk? n k r) fun r => r.1.Post (3 * (sizeOf s + (1 + sizeOf k + sizeOf os)) + 10) G := by
      fuel n
      cases r with
      | rs_flt _ => simp [Aggk?, Res.Post]
      | rs_ok s1 v =>
        obtain ⟨g1, g2, g3, g4⟩ := l1
        simp [Aggk?, Res.Post]; exact ⟨g1, g2, by omega, by omega⟩
    obtain ⟨⟨r, _⟩, e2, l2⟩ := key
    simp [Eval_rv?, e1, e2]; simpa using l2
  | rv_array os =>
    have hb := big2 (sizeOf os) (by simp; omega)
    simp at h big hb
    obtain ⟨⟨r, _⟩, e1, l1, l1'⟩ := Eval_ops?_sat (n := n) os s (sizeOf s + (1 + sizeOf os)) hr hs (by omega) (by omega)
    simp only at l1 l1'
    have key : Sat (Arrk? n r) fun r => r.1.Post (3 * (sizeOf s + (1 + sizeOf os)) + 10) G := by
      fuel n
      cases r with
      | rs_flt _ => simp [Arrk?, Res.Post]
      | rs_ok s1 v =>
        obtain ⟨g1, g2, g3, g4⟩ := l1
        simp [Arrk?, Res.Post]; exact ⟨g1, ⟨g2, l1' _ _ rfl⟩, by omega, by omega⟩
    obtain ⟨⟨r, _⟩, e2, l2⟩ := key
    simp [Eval_rv?, e1, e2]; simpa using l2
  | rv_repeat o k =>
    have hb := big2 (sizeOf k) (by simp; omega)
    simp at h big hb
    obtain ⟨⟨r, _⟩, e1, l1⟩ := Eval_op?_sat (n := n) o s hr hs (by omega)
    simp only at l1
    have key : Sat (Repk? n k r) fun r => r.1.Post (3 * (sizeOf s + (1 + sizeOf o + sizeOf k)) + 10) G := by
      fuel n
      cases r with
      | rs_flt _ => simp [Repk?, Res.Post]
      | rs_ok s1 v =>
        obtain ⟨g1, g2, g3, g4⟩ := l1
        obtain ⟨⟨w, _⟩, e2, m1, m2, m3⟩ := Reps?_sat (n := n) k v g2 (by omega)
        simp only at m1 m2 m3
        have := Nat.mul_le_mul_left (sizeOf k)
          (show sizeOf v + 1 ≤ sizeOf s + (1 + sizeOf o + sizeOf k) + 300 by omega)
        simp [Repk?, e2, Res.Post]; exact ⟨g1, ⟨m1, m2⟩, by omega, by omega⟩
    obtain ⟨⟨r, _⟩, e2, l2⟩ := key
    simp [Eval_rv?, e1, e2]; simpa using l2
  | rv_ref p b =>
    simp at h big
    cases b with
    | bk_mut =>
      obtain ⟨⟨a, _⟩, e1, l1⟩ := Acc?_sat (n := n) .m_wr p s hs (by omega)
      simp only at l1
      have key : Sat (Bmk? n a) fun r => r.1.Post (3 * sizeOf s + 10) (3 * sizeOf s + 10) := by
        fuel n
        cases a with
        | ac_flt _ => simp [Bmk?, Res.Post]
        | ac_ok s1 x =>
          obtain ⟨g1, g2, g3⟩ := l1
          cases s1 with | st_mk f k t =>
          obtain ⟨⟨r, _⟩, e2, l2⟩ := Setloc?_sat (n := n) (.st_mk f k t) x (.v_mloan k) g1 trivial (by omega)
          simp only at l2
          have key : Sat (Bmk2? n k r) fun r => r.1.Post (3 * sizeOf s + 10) (3 * sizeOf s + 10) := by
            fuel n
            cases r with
            | sr_flt _ => simp [Bmk2?, Res.Post]
            | sr_ok s2 v =>
              cases s2
              obtain ⟨m1, m2, m3⟩ := l2
              simp at m3 g2
              simp [Bmk2?, Res.Post]; exact ⟨m1, m2, by omega, by omega⟩
          obtain ⟨⟨r, _⟩, e3, l3⟩ := key
          simp [Bmk?, e2, e3]; exact l3
      obtain ⟨⟨r, _⟩, e2, l2⟩ := key
      simp [Eval_rv?, e1, e2]; exact l2.mono (by omega) (by omega)
    | bk_shr =>
      obtain ⟨⟨a, _⟩, e1, l1⟩ := Acc?_sat (n := n) .m_rd p s hs (by omega)
      simp only at l1
      have key : Sat (Bsk? n a) fun r => r.1.Post (3 * sizeOf s + 10) (3 * sizeOf s + 300 * sizeOf p + 10) := by
        fuel n
        cases a with
        | ac_flt _ => simp [Bsk?, Res.Post]
        | ac_ok s1 x =>
          obtain ⟨g1, g2, g3⟩ := l1
          cases x with
          | lc_shr l r => cases s1; simp at g2 g3; simp [Bsk?, Res.Post, Val.WF]; exact ⟨g1, by omega, by omega⟩
          | lc_meta _ => cases s1; simp [Bsk?, Res.Post]
          | lc_blk _ => cases s1; simp [Bsk?, Res.Post]
          | lc_stuck => cases s1; simp [Bsk?, Res.Post]
          | lc_own l r =>
            cases s1 with | st_mk f k t =>
            cases f with
            | fr_nil => simp [Bsk?, Res.Post]
            | fr_cons f fs =>
              have g3' := g3
              simp at g2 g3
              obtain ⟨⟨w, st, _⟩, e2, m1, m2, m3⟩ := Vatn?_sat (n := n) f l r g1.1 (by omega)
              simp only at m1 m2 m3
              have key : Sat (Bs2? n (.st_mk (.fr_cons f fs) k t) (.lc_own l r) w st)
                  fun r => r.1.Post (3 * sizeOf s + 10) (3 * sizeOf s + 300 * sizeOf p + 10) := by
                fuel n
                have b3 : ∀ q : Sres, q.Post (3 * sizeOf s + 9) → Sat (Bs3? n k q)
                    fun r => r.1.Post (3 * sizeOf s + 10) (3 * sizeOf s + 300 * sizeOf p + 10) := by
                  intro q hq
                  fuel n
                  cases q with
                  | sr_flt _ => simp [Bs3?, Res.Post]
                  | sr_ok s2 v =>
                    cases s2
                    obtain ⟨m1, m2, m3⟩ := hq
                    have := v.size_pos
                    simp at m3
                    simp [Bs3?, Res.Post, Val.WF]; exact ⟨m1, by omega, by omega⟩
                cases st with
                | vs_stuck => simp [Bs2?, Res.Post]
                | vs_blk _ => simp [Bs2?, Res.Post]
                | vs_ok =>
                  obtain ⟨_, ek⟩ := Kind?_eq (n := n) w (by omega)
                  by_cases h1 : w.kd = .kd_sloan
                  · cases w <;> simp [Val.kd] at h1; rename_i ls v _ _
                    simp at m2
                    obtain ⟨⟨q, _⟩, e3, l3⟩ := Setloc?_sat (n := n) (.st_mk (.fr_cons f fs) k t)
                      (.lc_own l r) (.v_sloan (.ns_cons k ls) v) g1 ⟨by simp, m1.2⟩ (by simp; omega)
                    obtain ⟨⟨r, _⟩, e4, l4⟩ := b3 q (by
                      cases q with
                      | sr_flt _ => trivial
                      | sr_ok s v => exact ⟨l3.1, l3.2.1, by have := l3.2.2; simp at this ⊢; omega⟩)
                    simp [Bs2?, e3, e4]; exact l4
                  · obtain ⟨⟨u⟩, e5, -⟩ := Kne?_sat (n := n) w.kd .kd_sloan h1 (by omega)
                    obtain ⟨⟨q, _⟩, e3, l3⟩ := Setloc?_sat (n := n) (.st_mk (.fr_cons f fs) k t)
                      (.lc_own l r) (.v_sloan (.ns_cons k .ns_nil) w) g1 ⟨by simp, m1⟩ (by simp; omega)
                    obtain ⟨⟨r, _⟩, e4, l4⟩ := b3 q (by
                      cases q with
                      | sr_flt _ => trivial
                      | sr_ok s v => exact ⟨l3.1, l3.2.1, by have := l3.2.2; simp at this ⊢; omega⟩)
                    cases w <;> simp only [Val.kd, not_true] at h1 e5 ek <;>
                      simp [Bs2?, ek, e5, e3, e4] <;> exact l4
              obtain ⟨⟨r, _⟩, e3, l3⟩ := key
              simp [Bsk?, e2, e3]; exact l3
      obtain ⟨⟨r, _⟩, e2, l2⟩ := key
      simp [Eval_rv?, e1, e2]; exact l2.mono (by omega) (by omega)

/-! ### The expression judgments are total -/

-- @tg: implements:: [[openspec:rs-semantics#Totality of expression judgments]]
/-- Every operand with well-formed constants evaluates in every well-formed state. -/
theorem eval_operand_total {o : Operand} {s : St} (ho : o.WF) (hs : s.WF) : ∃ r, Eval_op o s r :=
  let ⟨r, _, _⟩ := Eval_op?_sat o s ho hs (Nat.le_refl _); ⟨r.1, r.2⟩

-- @tg: implements:: [[openspec:rs-semantics#Totality of expression judgments]]
/-- Every rvalue with well-formed constants evaluates in every well-formed state. -/
theorem eval_rvalue_total {rv : Rvalue} {s : St} (hr : rv.WF) (hs : s.WF) : ∃ r, Eval_rv rv s r :=
  let ⟨r, _, _⟩ := Eval_rv?_sat rv s hr hs (Nat.le_refl _); ⟨r.1, r.2⟩

-- @tg: implements:: [[openspec:rs-semantics#Totality of expression judgments]]
/-- Reading a place: the access ends, and gives a fault or a location whose value can be read. -/
theorem read_place_total {p : Place} {s : St} (hs : s.WF) :
    ∃ a, Acc .m_rd p s a ∧ ∀ s' x, a = .ac_ok s' x → ∃ v, Rdloc s' x v :=
  let ⟨a, _, l⟩ := Acc?_sat .m_rd p s hs (Nat.le_refl _)
  ⟨a.1, a.2, fun s' x e => by
    have l : a.1.Post (sizeOf s) (sizeOf p) := l
    rw [e] at l
    obtain ⟨v, -, -⟩ := Rdloc?_sat s' x l.1 (Nat.le_refl _)
    exact ⟨v.1, v.2⟩⟩

-- @tg: implements:: [[openspec:rs-semantics#Totality of expression judgments]]
/-- Every write of a well-formed value into a well-formed state has an outcome. -/
theorem write_place_total {p : Place} {v : Val} {s : St} (hv : v.WF) (hs : s.WF) :
    ∃ o, Write p v s o :=
  let ⟨o, _, _⟩ := Write?_sat p v s hs hv (Nat.le_refl _); ⟨o.1, o.2⟩

/-- Why well-formedness is needed: no clause of `dob` covers a write to a value lent to nobody
(`v_sloan ns_nil`), which no run makes. -/
theorem dob_empty_lender {v : Val} {o : Obs} : ¬Dob .m_wr (.v_sloan .ns_nil v) o := fun h => nomatch h

/-! ### Statements without loops and calls -/

/-- No loop and no call. -/
def Stmt.LoopFree : Stmt → Prop
  | .s_loop _ | .s_call _ _ _ => False
  | .s_seq a b | .s_case _ a b => a.LoopFree ∧ b.LoopFree
  | .s_switch _ c | .s_switchd _ _ c | .s_default c => c.LoopFree
  | _ => True
/-- The constants of a statement are well formed. -/
def Stmt.WF : Stmt → Prop
  | .s_assign _ r => r.WF
  | .s_assert o _ _ => o.WF
  | .s_seq a b => a.WF ∧ b.WF
  | .s_case v a b => v.WF ∧ a.WF ∧ b.WF
  | .s_switch o c => o.WF ∧ c.WF
  | .s_switchd _ _ c | .s_default c => c.WF
  | _ => True
/-- The nesting depth of a statement, where a place, operand or rvalue counts its size. -/
noncomputable def Stmt.depth : Stmt → Nat
  | .s_seq a b | .s_case _ a b => max a.depth b.depth + 1
  | .s_assign p r => sizeOf p + sizeOf r
  | .s_live k | .s_dead k => sizeOf k + 1
  | .s_drop p => sizeOf p
  | .s_assert o _ _ => sizeOf o
  | .s_switch o c => sizeOf o + c.depth + 1
  | .s_switchd p _ c => sizeOf p + c.depth + 1
  | .s_default c => c.depth + 1
  | _ => 1

/-- A bound on the state's size after a loop-free statement of depth `d`, from size `σ`. -/
def stSize : Nat → Nat → Nat
  | 0, σ => σ
  | d + 1, σ => 2 * rvSize (stSize d (stSize d σ) + d + 1)
/-- Enough fuel for a loop-free statement of depth `d` in a state of size `σ`. -/
def fuelBound (d σ : Nat) : Nat := 1010 * (stSize d σ + d) + 5 * d + 3000

theorem rvSize_mono {a b : Nat} (h : a ≤ b) : rvSize a ≤ rvSize b :=
  Nat.mul_le_mul (by omega) (by omega)
theorem stSize_ge (d σ : Nat) : σ + d ≤ stSize d σ := by
  induction d generalizing σ with
  | zero => simp [stSize]
  | succ d ih =>
    have := rvSize_lin (stSize d (stSize d σ) + d + 1); have := ih σ; have := ih (stSize d σ)
    simp only [stSize]; omega
theorem stSize_mono (d : Nat) {σ τ : Nat} (h : σ ≤ τ) : stSize d σ ≤ stSize d τ := by
  induction d generalizing σ τ with
  | zero => exact h
  | succ d ih =>
    have := rvSize_mono (Nat.add_le_add_right (ih (ih h)) (d + 1))
    simp only [stSize]; simp only [← Nat.add_assoc] at this; omega
theorem stSize_twice (d σ : Nat) : stSize d (stSize d σ) ≤ stSize (d + 1) σ := by
  have := rvSize_lin (stSize d (stSize d σ) + d + 1); simp only [stSize]; omega
theorem stSize_le {d e : Nat} (h : d ≤ e) (σ : Nat) : stSize d σ ≤ stSize e σ := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rename_i e _
    show _ ≤ stSize (e + 1) σ
    have := stSize_twice e σ; have := stSize_ge e (stSize e σ); omega
/-- One leaf step of joint size `σ + d` fits in `stSize d σ`. -/
theorem stSize_leaf {d σ : Nat} (h : 1 ≤ d) : 2 * rvSize (σ + d) ≤ stSize d σ := by
  obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h1 := stSize_ge d σ; have h2 := stSize_ge d (stSize d σ)
  have := rvSize_mono (show σ + (d + 1) ≤ stSize d (stSize d σ) + d + 1 by omega)
  simp only [stSize]; omega
/-- A substatement run from a state that a shallower part produced. -/
theorem stSize_sub {d e σ τ : Nat} (hd : e ≤ d) (h : τ ≤ stSize d σ) :
    stSize e τ ≤ stSize (d + 1) σ ∧ fuelBound e τ + 5 ≤ fuelBound (d + 1) σ := by
  have h1 := stSize_mono e h
  have h2 := stSize_le hd (stSize d σ)
  have h3 := stSize_twice d σ
  refine ⟨by omega, ?_⟩
  simp only [fuelBound]; omega
theorem Stmt.depth_pos (s : Stmt) : 1 ≤ s.depth := by
  cases s <;> simp only [Stmt.depth] <;> try omega
  · rename_i p r; have := p.size_pos; omega
  · rename_i p; have := p.size_pos; omega
  · rename_i o _ _; cases o <;> simp <;> omega

/-- An outcome whose state is well formed and of size at most `k`. -/
def Outcome.Post (k : Nat) : Outcome → Prop
  | .o_ok s | .o_ret s | .o_break _ s | .o_continue _ s => s.WF ∧ sizeOf s ≤ k
  | _ => True
theorem Outcome.Post.mono {o : Outcome} {a b : Nat} (h : o.Post a) (hab : a ≤ b) : o.Post b := by
  cases o <;> first | trivial | exact ⟨h.1, Nat.le_trans h.2 hab⟩
theorem Outcome.WPost.post {o : Outcome} {a b : Nat} (h : o.WPost a) (hab : a ≤ b) : o.Post b := by
  cases o <;> first | trivial | exact ⟨h.1, Nat.le_trans h.2 hab⟩ | exact absurd h id

mutual
theorem Exec?_sat : ∀ {n} (F : Fntable) (s : Stmt) (st : St), s.LoopFree → s.WF → st.WF →
    fuelBound s.depth (sizeOf st) ≤ n →
    Sat (Exec? n F s st) fun o => o.1.Post (stSize s.depth (sizeOf st))
  | 0, _, _, _, _, _, _, h => absurd h (by simp only [fuelBound]; omega)
  | n + 1, F, s, st, hf, hw, hs, h => by
    have hge := stSize_ge s.depth (sizeOf st)
    have hleaf := stSize_leaf (σ := sizeOf st) s.depth_pos
    have hlin := rvSize_lin (sizeOf st + s.depth)
    have hself : sizeOf st ≤ stSize s.depth (sizeOf st) := by omega
    have h' := h
    simp only [fuelBound] at h
    cases s with
    | s_loop _ => exact absurd hf id
    | s_call _ _ _ => exact absurd hf id
    | s_nop => simp [Exec?, Outcome.Post]; exact ⟨hs, hself⟩
    | s_mention _ => simp [Exec?, Outcome.Post]; exact ⟨hs, hself⟩
    | s_break _ => simp [Exec?, Outcome.Post]; exact ⟨hs, hself⟩
    | s_continue _ => simp [Exec?, Outcome.Post]; exact ⟨hs, hself⟩
    | s_return => simp [Exec?, Outcome.Post]; exact ⟨hs, hself⟩
    | s_panic => simp [Exec?, Outcome.Post]
    | s_ub => simp [Exec?, Outcome.Post]
    | s_case _ _ _ => simp [Exec?, Outcome.Post]
    | s_default _ => simp [Exec?, Outcome.Post]
    | s_nomatch => simp [Exec?, Outcome.Post]
    | s_live k =>
      simp only [Stmt.depth] at *
      obtain ⟨⟨o, _⟩, e, l⟩ := Write?_sat (n := n) (.pl_local k) .v_bot st hs trivial (by simp; omega)
      simp at l
      simp [Exec?, e]; exact l.post (by omega)
    | s_dead k =>
      simp only [Stmt.depth] at *
      obtain ⟨⟨o, _⟩, e, l⟩ := Write?_sat (n := n) (.pl_local k) .v_bot st hs trivial (by simp; omega)
      simp at l
      simp [Exec?, e]; exact l.post (by omega)
    | s_drop p =>
      simp only [Stmt.depth] at *
      obtain ⟨⟨o, _⟩, e, l⟩ := Write?_sat (n := n) p .v_bot st hs trivial (by simp; omega)
      simp at l
      simp [Exec?, e]; exact l.post (by omega)
    | s_assign p r =>
      simp only [Stmt.depth] at *
      have hm := rvSize_mono (show sizeOf st + sizeOf r ≤ sizeOf st + (sizeOf p + sizeOf r) by omega)
      obtain ⟨⟨q, _⟩, e, l⟩ := Eval_rv?_sat (n := n) r st hw hs (by omega)
      simp only at l
      have key : Sat (Asgk? n p q) fun o => o.1.Post (stSize (sizeOf p + sizeOf r) (sizeOf st)) := by
        fuel n
        cases q with
        | rs_flt _ => simp [Asgk?, Outcome.Post]
        | rs_ok s1 v =>
          obtain ⟨g1, g2, g3, g4⟩ := l
          obtain ⟨⟨o, _⟩, e, l⟩ := Write?_sat (n := n) p v s1 g1 g2 (by omega)
          simp [Asgk?, e]; exact l.post (by omega)
      obtain ⟨⟨o, _⟩, e2, l2⟩ := key
      simp [Exec?, e, e2]; exact l2
    | s_assert o b k =>
      simp only [Stmt.depth] at *
      obtain ⟨⟨r, _⟩, e, l⟩ := Eval_op?_sat (n := n) o st hw hs (by omega)
      simp only at l
      have key : Sat (Assk? n b k r) fun x => x.1.Post (stSize (sizeOf o) (sizeOf st)) := by
        fuel n
        cases r with
        | rs_flt _ => simp [Assk?, Outcome.Post]
        | rs_ok s1 v =>
          obtain ⟨g1, g2, g3, g4⟩ := l
          obtain ⟨_, ek⟩ := Kind?_eq (n := n) v (by omega)
          by_cases h1 : v.kd = .kd_bool
          · cases v <;> simp [Val.kd] at h1; rename_i c _ _
            by_cases hc : b = c
            · subst hc
              simp [Assk?, decEq_true, Outcome.Post]; exact ⟨g1, by omega⟩
            · have hb : ∃ p, Bne? n b = some ⟨c, p⟩ := by
                fuel n; cases b <;> cases c <;> first | exact absurd rfl hc | exact ⟨_, rfl⟩
              obtain ⟨p, hb⟩ := hb
              simp [Assk?, decEq_false hc, hb, decEq_true, Outcome.Post]
          · obtain ⟨⟨q⟩, e2, -⟩ := Kne?_sat (n := n) v.kd .kd_bool h1 (by omega)
            cases v <;> simp only [Val.kd, not_true] at h1 e2 ek <;>
              simp [Assk?, ek, e2, Outcome.Post]
      obtain ⟨⟨o, _⟩, e2, l2⟩ := key
      simp [Exec?, e, e2]; exact l2
    | s_seq a b =>
      simp only [Stmt.depth] at *
      obtain ⟨h1, h2⟩ := stSize_sub (σ := sizeOf st) (Nat.le_max_left a.depth b.depth)
        (show sizeOf st ≤ _ by have := stSize_ge (max a.depth b.depth) (sizeOf st); omega)
      obtain ⟨⟨o, _⟩, e, l⟩ := Exec?_sat (n := n) F a st hf.1 hw.1 hs (by omega)
      simp only at l
      have key : Sat (Seqk? n F b o) fun x => x.1.Post (stSize (max a.depth b.depth + 1) (sizeOf st)) := by
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        cases o with
        | o_ok s1 =>
          obtain ⟨g1, g2⟩ := l
          obtain ⟨h3, h4⟩ := stSize_sub (σ := sizeOf st) (Nat.le_max_right a.depth b.depth)
            (Nat.le_trans g2 (stSize_le (Nat.le_max_left _ _) _))
          obtain ⟨⟨o, _⟩, e, l⟩ := Exec?_sat (n := n) F b s1 hf.2 hw.2 g1 (by omega)
          simp [Seqk?, e]; exact l.mono h3
        | _ => simp [Seqk?]; exact l.mono h1
      obtain ⟨⟨o, _⟩, e2, l2⟩ := key
      simp [Exec?, e, e2]; exact l2
    | s_switch o c =>
      simp only [Stmt.depth] at *
      have hc := c.depth_pos
      have hl2 := stSize_leaf (σ := sizeOf st) (show 1 ≤ sizeOf o + c.depth by omega)
      have hl3 := rvSize_lin (sizeOf st + (sizeOf o + c.depth))
      obtain ⟨⟨r, _⟩, e, l⟩ := Eval_op?_sat (n := n) o st hw.1 hs (by omega)
      simp only at l
      have key := Swk?_sat (n := n) F c r (stSize (sizeOf o + c.depth) (sizeOf st)) _ hf hw.2
        (l.mono (by omega) (Nat.le_refl _)) (by
          have := (stSize_sub (σ := sizeOf st) (show c.depth ≤ sizeOf o + c.depth by omega) (Nat.le_refl _)).2
          omega)
      obtain ⟨⟨x, _⟩, e2, l2⟩ := key
      simp [Exec?, e, e2]
      exact l2.mono (stSize_sub (show c.depth ≤ sizeOf o + c.depth by omega) (Nat.le_refl _)).1
    | s_switchd p t c =>
      simp only [Stmt.depth] at *
      have hc := c.depth_pos
      have ht := t.size
      have hl2 := stSize_leaf (σ := sizeOf st) (show 1 ≤ sizeOf p + c.depth by omega)
      have hl3 := rvSize_lin (sizeOf st + (sizeOf p + c.depth))
      obtain ⟨⟨r, _⟩, e, l⟩ := Eval_rv?_sat (n := n) (.rv_discr p t) st trivial hs (by simp; omega)
      simp only at l
      have key := Swk?_sat (n := n) F c r (stSize (sizeOf p + c.depth) (sizeOf st)) _ hf hw
        (l.mono (by simp; omega) (Nat.le_refl _)) (by
          have := (stSize_sub (σ := sizeOf st) (show c.depth ≤ sizeOf p + c.depth by omega) (Nat.le_refl _)).2
          omega)
      obtain ⟨⟨x, _⟩, e2, l2⟩ := key
      simp [Exec?, e, e2]
      exact l2.mono (stSize_sub (show c.depth ≤ sizeOf p + c.depth by omega) (Nat.le_refl _)).1
theorem Swk?_sat : ∀ {n} (F : Fntable) (c : Stmt) (r : Res) (σ b : Nat), c.LoopFree → c.WF →
    r.Post σ b → fuelBound c.depth σ + 1 ≤ n →
    Sat (Swk? n F c r) fun o => o.1.Post (stSize c.depth σ)
  | 0, _, _, _, _, _, _, _, _, h => absurd h (by omega)
  | n + 1, F, c, .rs_flt _, σ, b, _, _, _, _ => by simp [Swk?, Outcome.Post]
  | n + 1, F, c, .rs_ok s v, σ, b, hf, hw, hr, h => by
    obtain ⟨g1, g2, g3, -⟩ := hr
    have hm := stSize_mono c.depth g3
    obtain ⟨⟨o, _⟩, e, l⟩ := Pick?_sat (n := n) F c v s hf hw g2 g1 (by simp only [fuelBound] at *; omega)
    simp [Swk?, e]; exact l.mono hm
theorem Pick?_sat : ∀ {n} (F : Fntable) (c : Stmt) (v : Val) (st : St), c.LoopFree → c.WF → v.WF →
    st.WF → fuelBound c.depth (sizeOf st) ≤ n →
    Sat (Pick? n F c v st) fun o => o.1.Post (stSize c.depth (sizeOf st))
  | 0, _, _, _, _, _, _, _, _, h => absurd h (by simp only [fuelBound]; omega)
  | n + 1, F, c, v, st, hf, hw, hv, hs, h => by
    have h0 : 3000 ≤ n + 1 := by simp only [fuelBound] at h; omega
    have bad : ∀ c, (∃ p, Is_case? n c = some ⟨.k0, p⟩) → ∀ b, (∀ x y z, c ≠ .s_case x y z) →
        (∀ x, c ≠ .s_default x) → c ≠ .s_nomatch →
        Sat (Pick? (n + 1) F c v st) fun o => o.1.Post b := by
      intro c ⟨p, e⟩ b h1 h2 h3
      cases c <;> first
        | exact absurd rfl (h1 _ _ _)
        | exact absurd rfl (h2 _)
        | exact absurd rfl h3
        | simp [Pick?, e, Outcome.Post]
    cases c with
    | s_loop _ => exact absurd hf id
    | s_call _ _ _ => exact absurd hf id
    | s_nomatch => simp [Pick?, Outcome.Post]
    | s_default b =>
      simp only [Stmt.depth] at *
      obtain ⟨h1, h2⟩ := stSize_sub (σ := sizeOf st) (Nat.le_refl b.depth)
        (show sizeOf st ≤ _ by have := stSize_ge b.depth (sizeOf st); omega)
      obtain ⟨⟨o, _⟩, e, l⟩ := Exec?_sat (n := n) F b st hf hw hs (by omega)
      simp [Pick?, e]; exact l.mono h1
    | s_case w a b =>
      simp only [Stmt.depth] at *
      have hle : sizeOf st ≤ stSize (max a.depth b.depth) (sizeOf st) := by
        have := stSize_ge (max a.depth b.depth) (sizeOf st); omega
      obtain ⟨h1, h2⟩ := stSize_sub (σ := sizeOf st) (Nat.le_max_left a.depth b.depth) hle
      obtain ⟨h3, h4⟩ := stSize_sub (σ := sizeOf st) (Nat.le_max_right a.depth b.depth) hle
      obtain ⟨⟨k, _⟩, e, -⟩ := Veqs?_sat (n := n) v w hv hw.1 (by omega)
      have key : Sat (Pickk? n F k a b v st) fun x => x.1.Post (stSize (max a.depth b.depth + 1) (sizeOf st)) := by
        obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        cases k with
        | k1 =>
          obtain ⟨⟨o, _⟩, e, l⟩ := Exec?_sat (n := n) F a st hf.1 hw.2.1 hs (by omega)
          simp [Pickk?, e]; exact l.mono h1
        | k0 =>
          obtain ⟨⟨o, _⟩, e, l⟩ := Pick?_sat (n := n) F b v st hf.2 hw.2.2 hv hs (by omega)
          simp [Pickk?, e]; exact l.mono h3
      obtain ⟨⟨o, _⟩, e2, l2⟩ := key
      simp [Pick?, e, e2]; exact l2
    | _ =>
      refine bad _ ?_ _ (by simp) (by simp) (by simp)
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact ⟨_, rfl⟩
end

-- @tg: implements:: [[openspec:rs-semantics#Exec is total on loop-free code]]
/-- `exec?` returns an outcome on every well-formed statement without loops and calls, from every
well-formed state, for every fuel above a bound computed from the statement's depth and the state's
size. The function table is not used: there are no calls. -/
theorem exec?_loopfree_total {n : Nat} {F : Fntable} {s : Stmt} {st : St} (hf : s.LoopFree)
    (hw : s.WF) (hs : st.WF) (h : fuelBound s.depth (sizeOf st) ≤ n) :
    ∃ o, exec? n F s st = some o := by
  obtain ⟨o, e, -⟩ := Exec?_sat F s st hf hw hs h
  exact ⟨o.1, by simp [exec?, e]⟩

/-! ### Why the state must be well formed -/

/-- An ill-formed state: the only local holds a value lent to nobody. No run makes one. -/
def strayLender : St := .st_mk (.fr_cons (.v_cons (.v_sloan .ns_nil .v_bot) .v_nil) .fr_nil) .z .tr_nil
theorem strayLender_stuck {F : Fntable} {o : Outcome} :
    ¬Exec F (.s_drop (.pl_local .z)) strayLender o := by
  intro h
  cases h; rename_i h
  cases h; rename_i h1 h2
  cases h2; rename_i ha hl
  cases ha
  cases hl
  rename_i hb _
  cases hb; rename_i hb
  cases hb
  · rename_i hb
    cases hb; rename_i hb
    cases hb
  · rename_i hk hi
    cases hi; cases hk; rename_i h; cases h; rename_i h; exact (Kne.irrefl h).elim
/-- `exec?` gives no outcome on this loop-free statement at any fuel, so `exec?_loopfree_total` is
false without `st.WF`. -/
theorem strayLender_none {F : Fntable} (n : Nat) :
    exec? n F (.s_drop (.pl_local .z)) strayLender = none := by
  cases h : exec? n F (.s_drop (.pl_local .z)) strayLender with
  | none => rfl
  | some o => exact absurd (exec?_sound h) strayLender_stuck

end LambdaHoare.Rust.Llbc
