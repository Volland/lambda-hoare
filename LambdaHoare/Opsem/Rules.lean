import LHL.Opsem.Scope

/-!
# Opsem rules: derived rules over `LHL.Safe`, proved from `BigStep`

`SafeD F Γ c Q σ` is a derivation that `c`, run from `σ`, cannot fault and reaches only exits in
`Q`, calls being justified by the contracts `Γ`. Its rules are those of LHL's `WpD`
(`LHL/WP/WP.lean:83`), restated here because the opsem arm's scope (`LHL.Opsem.Scope`: `Core`,
`Notation`, `Interp.Sound`, `Lib.Data`) has no `WpD`. `safe_of` proves every derivation sound for
`LHL.Safe` by induction on the `BigStep` run, under a table whose contracts every body derives
(`Valid`), which gives recursion. `holds_of_specs` turns one derivation per contract and one for
`main` into `LHL.Holds`.

Each case of the induction is headed by the `BigStep` constructor it inverts, with its line in
`LHL/Core.lean` (`scripts/check-mirror.py --opsem`). This file imports only `LHL.Opsem.Scope`
and uses no other `LambdaHoare` constant: it can be inlined into an opsem submission.
-/

namespace LambdaHoare.Opsem

open LHL

-- @tg: implements:: [[openspec:lh-opsem#Safe rules by BigStep inversion]]
-- @tg: implements:: [[openspec:lh-opsem#Opsem rule library is small enough to inline]]

/-- What `c₁` owes in `c₁ ;; c₂`, and a loop body owes: `M` on fall-through, `Q` on a return. -/
def onOk (M : Assn) (Q : Exit → Prop) : Exit → Prop
  | .ok σ => M σ
  | .ret mv σ => Q (.ret mv σ)

/-- A derivation of `Safe F c σ Q` with calls by the contracts `Γ`. -/
inductive SafeD (F : ProcTable) (Γ : PName → Contract) : Cmd → (Exit → Prop) → State → Prop where
  | skip {Q σ} : Q (.ok σ) → SafeD F Γ .skip Q σ
  | lassign {Q σ x e v} : evalExpr e σ = .ok v → Q (.ok (σ.updLocal x v)) →
      SafeD F Γ (.lassign x e) Q σ
  | gassign {Q σ gx e v} : evalExpr e σ = .ok v → Q (.ok (σ.updGVar gx v)) →
      SafeD F Γ (.gassign gx e) Q σ
  | store {Q σ ga idx val i v} : evalExpr idx σ = .ok i → evalExpr val σ = .ok v →
      0 ≤ i → i.toNat < (σ.glob.arrs ga).length →
      Q (.ok (σ.updArr ga ((σ.glob.arrs ga).set i.toNat v))) → SafeD F Γ (.store ga idx val) Q σ
  | havocL {Q σ x} : (∀ v, Q (.ok (σ.updLocal x v))) → SafeD F Γ (.havocL x) Q σ
  | havocG {Q σ gx} : (∀ v, Q (.ok (σ.updGVar gx v))) → SafeD F Γ (.havocG gx) Q σ
  | assert {Q σ b} : evalBExpr b σ = .ok true → Q (.ok σ) → SafeD F Γ (.assert b) Q σ
  | assume_true {Q σ b} : evalBExpr b σ = .ok true → Q (.ok σ) → SafeD F Γ (.assume b) Q σ
  | assume_false {Q σ b} : evalBExpr b σ = .ok false → SafeD F Γ (.assume b) Q σ
  | ret {Q σ} : Q (.ret none σ) → SafeD F Γ .ret Q σ
  | retv {Q σ e v} : evalExpr e σ = .ok v → Q (.ret (some v) σ) → SafeD F Γ (.retv e) Q σ
  | seq {Q σ c₁ c₂} (M : Assn) : SafeD F Γ c₁ (onOk M Q) σ → (∀ τ, M τ → SafeD F Γ c₂ Q τ) →
      SafeD F Γ (.seq c₁ c₂) Q σ
  | ite_true {Q σ b c₁ c₂} : evalBExpr b σ = .ok true → SafeD F Γ c₁ Q σ →
      SafeD F Γ (.ite b c₁ c₂) Q σ
  | ite_false {Q σ b c₁ c₂} : evalBExpr b σ = .ok false → SafeD F Γ c₂ Q σ →
      SafeD F Γ (.ite b c₁ c₂) Q σ
  | whileDo {Q σ b c} (I : Assn) : I σ → (∀ τ, I τ → ∃ bv, evalBExpr b τ = .ok bv) →
      (∀ τ, I τ → evalBExpr b τ = .ok true → SafeD F Γ c (onOk I Q) τ) →
      (∀ τ, I τ → evalBExpr b τ = .ok false → Q (.ok τ)) → SafeD F Γ (.whileDo b c) Q σ
  | call {Q σ p args vs proc} : evalArgs args σ = .ok vs → F p = some proc →
      (Γ p).pre (σ.glob, vs) →
      (∀ e, (Γ p).post (σ.glob, vs) e → Q (.ok { glob := e.state.glob, loc := σ.loc })) →
      SafeD F Γ (.call p args) Q σ
  | lcall {Q σ x p args vs proc} : evalArgs args σ = .ok vs → F p = some proc →
      (Γ p).pre (σ.glob, vs) →
      (∀ e, (Γ p).post (σ.glob, vs) e →
        ∃ v, e.retVal = some v ∧ Q (.ok { glob := e.state.glob, loc := upd σ.loc x v })) →
      SafeD F Γ (.lcall x p args) Q σ

/-- Every body derives its contract from the entry of every call the precondition admits. -/
def Valid (F : ProcTable) (Γ : PName → Contract) : Prop :=
  ∀ p proc (i : InitialState), F p = some proc → (Γ p).pre i →
    SafeD F Γ proc.body ((Γ p).post i) (calleeEntry i.1 proc i.2)

section
variable {F : ProcTable} {Γ : PName → Contract}

private theorem body_meets (hΓ : Valid F Γ) {p : PName} {proc : Proc} {i : InitialState}
    {o : Except Fault Exit} (hp : F p = some proc) (hpre : (Γ p).pre i)
    (ih : ∀ Q, SafeD F Γ proc.body Q (calleeEntry i.1 proc i.2) → ∃ e, o = .ok e ∧ Q e) :
    ∃ e, o = .ok e ∧ (Γ p).post i e :=
  ih _ (hΓ p proc i hp hpre)

private theorem sound_run (hΓ : Valid F Γ) {c : Cmd} {σ : State} {o : Except Fault Exit}
    (run : BigStep F c σ o) : ∀ Q, SafeD F Γ c Q σ → ∃ e, o = .ok e ∧ Q e := by
  induction run with
  -- BigStep.skip — Core.lean:L431
  | skip => intro _ d; cases d with | skip h => exact ⟨_, rfl, h⟩
  -- BigStep.lassign_ok — Core.lean:L433
  | lassign_ok he =>
      intro _ d; cases d with | lassign he' h => rw [he] at he'; cases he'; exact ⟨_, rfl, h⟩
  -- BigStep.lassign_err — Core.lean:L436
  | lassign_err he => intro _ d; cases d with | lassign he' _ => rw [he] at he'; cases he'
  -- BigStep.gassign_ok — Core.lean:L439
  | gassign_ok he =>
      intro _ d; cases d with | gassign he' h => rw [he] at he'; cases he'; exact ⟨_, rfl, h⟩
  -- BigStep.gassign_err — Core.lean:L442
  | gassign_err he => intro _ d; cases d with | gassign he' _ => rw [he] at he'; cases he'
  -- BigStep.store_ok — Core.lean:L445
  | store_ok hi hv =>
      intro _ d; cases d with
      | store hi' hv' _ _ h => rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'; exact ⟨_, rfl, h⟩
  -- BigStep.store_oob — Core.lean:L452
  | store_oob hi _ hn =>
      intro _ d; cases d with
      | store hi' _ h0 hlt _ => rw [hi] at hi'; cases hi'; exact absurd ⟨h0, hlt⟩ hn
  -- BigStep.store_err_idx — Core.lean:L457
  | store_err_idx hi => intro _ d; cases d with | store hi' _ _ _ _ => rw [hi] at hi'; cases hi'
  -- BigStep.store_err_val — Core.lean:L460
  | store_err_val hi hv =>
      intro _ d; cases d with
      | store hi' hv' _ _ _ => rw [hi] at hi'; cases hi'; rw [hv] at hv'; cases hv'
  -- BigStep.havocL — Core.lean:L464
  | havocL v => intro _ d; cases d with | havocL h => exact ⟨_, rfl, h v⟩
  -- BigStep.havocG — Core.lean:L466
  | havocG v => intro _ d; cases d with | havocG h => exact ⟨_, rfl, h v⟩
  -- BigStep.assert_ok — Core.lean:L468
  | assert_ok _ => intro _ d; cases d with | assert _ h => exact ⟨_, rfl, h⟩
  -- BigStep.assert_false — Core.lean:L471
  | assert_false hb => intro _ d; cases d with | assert hb' _ => rw [hb] at hb'; cases hb'
  -- BigStep.assert_err — Core.lean:L474
  | assert_err hb => intro _ d; cases d with | assert hb' _ => rw [hb] at hb'; cases hb'
  -- BigStep.assume_ok — Core.lean:L477
  | assume_ok hb =>
      intro _ d; cases d with
      | assume_true _ h => exact ⟨_, rfl, h⟩
      | assume_false hb' => rw [hb] at hb'; cases hb'
  -- BigStep.assume_err — Core.lean:L480
  | assume_err hb =>
      intro _ d; cases d with
      | assume_true hb' _ => rw [hb] at hb'; cases hb'
      | assume_false hb' => rw [hb] at hb'; cases hb'
  -- BigStep.ret — Core.lean:L483
  | ret => intro _ d; cases d with | ret h => exact ⟨_, rfl, h⟩
  -- BigStep.retv_ok — Core.lean:L485
  | retv_ok he =>
      intro _ d; cases d with | retv he' h => rw [he] at he'; cases he'; exact ⟨_, rfl, h⟩
  -- BigStep.retv_err — Core.lean:L488
  | retv_err he => intro _ d; cases d with | retv he' _ => rw [he] at he'; cases he'
  -- BigStep.call_err_args — Core.lean:L491
  | call_err_args ha => intro _ d; cases d with | call ha' _ _ _ => rw [ha] at ha'; cases ha'
  -- BigStep.call_undef — Core.lean:L494
  | call_undef ha hp =>
      intro _ d; cases d with
      | call ha' hp' _ _ => rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
  -- BigStep.call_err_body — Core.lean:L498
  | call_err_body ha hp _ ih =>
      intro _ d; cases d with
      | call ha' hp' hpre _ =>
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨_, he, _⟩ := body_meets hΓ hp hpre ih; cases he
  -- BigStep.call_ok — Core.lean:L503
  | call_ok ha hp _ ih =>
      intro _ d; cases d with
      | call ha' hp' hpre hpost =>
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨_, he, h⟩ := body_meets hΓ hp hpre ih
          cases he; exact ⟨_, rfl, hpost _ h⟩
  -- BigStep.lcall_err_args — Core.lean:L509
  | lcall_err_args ha => intro _ d; cases d with | lcall ha' _ _ _ => rw [ha] at ha'; cases ha'
  -- BigStep.lcall_undef — Core.lean:L512
  | lcall_undef ha hp =>
      intro _ d; cases d with
      | lcall ha' hp' _ _ => rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
  -- BigStep.lcall_err_body — Core.lean:L516
  | lcall_err_body ha hp _ ih =>
      intro _ d; cases d with
      | lcall ha' hp' hpre _ =>
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨_, he, _⟩ := body_meets hΓ hp hpre ih; cases he
  -- BigStep.lcall_ok — Core.lean:L521
  | lcall_ok ha hp _ ih =>
      intro _ d; cases d with
      | lcall ha' hp' hpre hpost =>
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨_, he, h⟩ := body_meets hΓ hp hpre ih
          cases he
          obtain ⟨v, hv, hq⟩ := hpost _ h
          cases hv; exact ⟨_, rfl, hq⟩
  -- BigStep.lcall_noval — Core.lean:L527
  | lcall_noval ha hp _ hnone ih =>
      intro _ d; cases d with
      | lcall ha' hp' hpre hpost =>
          rw [ha] at ha'; cases ha'; rw [hp] at hp'; cases hp'
          obtain ⟨_, he, h⟩ := body_meets hΓ hp hpre ih
          cases he
          obtain ⟨v, hv, _⟩ := hpost _ h
          rw [hnone] at hv; cases hv
  -- BigStep.seq_err — Core.lean:L533
  | seq_err _ ih =>
      intro _ d; cases d with | seq _ d₁ _ => obtain ⟨_, he, _⟩ := ih _ d₁; cases he
  -- BigStep.seq_ret — Core.lean:L536
  | seq_ret _ ih =>
      intro _ d; cases d with
      | seq _ d₁ _ => obtain ⟨_, he, h⟩ := ih _ d₁; cases he; exact ⟨_, rfl, h⟩
  -- BigStep.seq_ok — Core.lean:L539
  | seq_ok _ _ ih₁ ih₂ =>
      intro _ d; cases d with
      | seq _ d₁ d₂ => obtain ⟨_, he, h⟩ := ih₁ _ d₁; cases he; exact ih₂ _ (d₂ _ h)
  -- BigStep.ite_err — Core.lean:L543
  | ite_err hb =>
      intro _ d; cases d with
      | ite_true hb' _ => rw [hb] at hb'; cases hb'
      | ite_false hb' _ => rw [hb] at hb'; cases hb'
  -- BigStep.ite_true — Core.lean:L546
  | ite_true hb _ ih =>
      intro _ d; cases d with
      | ite_true _ d₁ => exact ih _ d₁
      | ite_false hb' _ => rw [hb] at hb'; cases hb'
  -- BigStep.ite_false — Core.lean:L550
  | ite_false hb _ ih =>
      intro _ d; cases d with
      | ite_true hb' _ => rw [hb] at hb'; cases hb'
      | ite_false _ d₂ => exact ih _ d₂
  -- BigStep.while_err — Core.lean:L554
  | while_err hb =>
      intro _ d; cases d with
      | whileDo _ hI hg _ _ => obtain ⟨_, hb'⟩ := hg _ hI; rw [hb] at hb'; cases hb'
  -- BigStep.while_false — Core.lean:L557
  | while_false hb =>
      intro _ d; cases d with | whileDo _ hI _ _ hexit => exact ⟨_, rfl, hexit _ hI hb⟩
  -- BigStep.while_true_ok — Core.lean:L560
  | while_true_ok hb _ _ ihc ihw =>
      intro _ d; cases d with
      | whileDo I hI hg hbody hexit =>
          obtain ⟨_, he, h⟩ := ihc _ (hbody _ hI hb)
          cases he; exact ihw _ (.whileDo I h hg hbody hexit)
  -- BigStep.while_true_ret — Core.lean:L565
  | while_true_ret hb _ ih =>
      intro _ d; cases d with
      | whileDo _ hI _ hbody _ =>
          obtain ⟨_, he, h⟩ := ih _ (hbody _ hI hb); cases he; exact ⟨_, rfl, h⟩
  -- BigStep.while_true_err — Core.lean:L569
  | while_true_err hb _ ih =>
      intro _ d; cases d with
      | whileDo _ hI _ hbody _ => obtain ⟨_, he, _⟩ := ih _ (hbody _ hI hb); cases he

-- @tg: implements:: [[openspec:lh-opsem#Opsem sequence and loop rules]]
/-- **Soundness**: under a valid table, a derivation gives `LHL.Safe`. -/
theorem safe_of (hΓ : Valid F Γ) {c : Cmd} {σ : State} {Q : Exit → Prop}
    (d : SafeD F Γ c Q σ) : Safe F c σ Q :=
  fun _ run => sound_run hΓ run _ d

/-! ## Derived rules the clauses emit -/

theorem SafeD.ite_cases {b : BExpr} {c₁ c₂ : Cmd} {Q : Exit → Prop} {σ : State}
    (ht : evalBExpr b σ = .ok true → SafeD F Γ c₁ Q σ)
    (hf : evalBExpr b σ = .ok false → SafeD F Γ c₂ Q σ)
    (hdef : ∃ bv, evalBExpr b σ = .ok bv) : SafeD F Γ (.ite b c₁ c₂) Q σ := by
  obtain ⟨bv, hb⟩ := hdef
  cases bv with
  | true => exact .ite_true hb (ht hb)
  | false => exact .ite_false hb (hf hb)

theorem SafeD.assume_iff {b : BExpr} {Q : Exit → Prop} {σ : State} :
    SafeD F Γ (.assume b) Q σ ↔
      (∃ bv, evalBExpr b σ = .ok bv) ∧ (evalBExpr b σ = .ok true → Q (.ok σ)) := by
  constructor
  · intro h
    cases h with
    | assume_true hb h => exact ⟨⟨_, hb⟩, fun _ => h⟩
    | assume_false hb => exact ⟨⟨_, hb⟩, fun h => by rw [hb] at h; cases h⟩
  · rintro ⟨⟨bv, hb⟩, h⟩
    cases bv with
    | true => exact .assume_true hb (h hb)
    | false => exact .assume_false hb

end

/-! ## Evaluation, from `LHL.Core`'s definitions

The opsem scope has no evaluation lemmas (`LHL.Lib.Eval` is outside it), so the equations
residual goals need are restated here, after `LHL/Lib/Eval.lean` and `LHL/WP/WPHelpers.lean`,
each proved from the definitions. `opsem_eval` is `simp only` over them, `LHL.Lib.Data`'s
operator and array lemmas (in scope) and Lean's simprocs for literals. -/

namespace Eval
variable {σ : State} {ε α β : Type}

theorem bind_ok (a : α) (f : α → Except ε β) : (Except.ok a : Except ε α).bind f = f a := rfl
theorem bind_error (k : ε) (f : α → Except ε β) : (Except.error k : Except ε α).bind f = .error k := rfl
theorem ite_bind (c : Prop) [Decidable c] (a b : Except ε α) (f : α → Except ε β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by split <;> rfl
theorem ite_ok (c : Prop) [Decidable c] (a b : α) :
    (if c then (.ok a : Except ε α) else .ok b) = .ok (if c then a else b) := by split <;> rfl
theorem ite_error_right_eq_ok (c : Prop) [Decidable c] (r : Except ε α) (k : ε) (v : α) :
    ((if c then r else .error k) = .ok v) ↔ c ∧ r = .ok v := by split <;> simp_all
theorem ite_error_left_eq_ok (c : Prop) [Decidable c] (r : Except ε α) (k : ε) (v : α) :
    ((if c then .error k else r) = .ok v) ↔ ¬ c ∧ r = .ok v := by split <;> simp_all

theorem lit {n : Int} : evalExpr (.lit n) σ = .ok n := rfl
theorem lvar {x : Var} : evalExpr (.lvar x) σ = .ok (σ.loc x) := rfl
theorem gvar {gx : GVar} : evalExpr (.gvar gx) σ = .ok (σ.glob.vars gx) := rfl
theorem aread {ga : GAVar} {idx : Expr} :
    evalExpr (.aread ga idx) σ = (evalExpr idx σ).bind fun i =>
      if 0 ≤ i ∧ i.toNat < (σ.glob.arrs ga).length then .ok ((σ.glob.arrs ga)[i.toNat]?.getD 0)
      else .error .readOutOfBounds := by
  cases h : evalExpr idx σ with
  | error k => simp [evalExpr, h, bind_error]
  | ok i =>
      by_cases h0 : 0 ≤ i
      · by_cases hlt : i.toNat < (σ.glob.arrs ga).length <;> simp [evalExpr, h, h0, hlt, bind_ok]
      · simp [evalExpr, h, h0, bind_ok]
theorem intBinop {op : IntBinOp} {e₁ e₂ : Expr} : evalExpr (.intBinop op e₁ e₂) σ =
    (evalExpr e₁ σ).bind fun v₁ => (evalExpr e₂ σ).bind fun v₂ => op.apply v₁ v₂ := by
  simp only [evalExpr]; cases evalExpr e₁ σ <;> cases evalExpr e₂ σ <;> rfl
theorem intUnop {op : IntUnOp} {e : Expr} :
    evalExpr (.intUnop op e) σ = (evalExpr e σ).bind fun v => .ok (op.apply v) := by
  simp only [evalExpr]; cases evalExpr e σ <;> rfl
theorem args_nil : evalArgs [] σ = .ok [] := rfl
theorem args_cons {e : Expr} {es : List Expr} : evalArgs (e :: es) σ =
    (evalExpr e σ).bind fun v => (evalArgs es σ).bind fun vs => .ok (v :: vs) := by
  simp only [evalArgs]; cases evalExpr e σ <;> cases evalArgs es σ <;> rfl
theorem tt : evalBExpr .tt σ = .ok true := rfl
theorem ff : evalBExpr .ff σ = .ok false := rfl
theorem intCmp {op : IntCmpOp} {e₁ e₂ : Expr} : evalBExpr (.intCmp op e₁ e₂) σ =
    (evalExpr e₁ σ).bind fun v₁ => (evalExpr e₂ σ).bind fun v₂ => .ok (op.apply v₁ v₂) := by
  simp only [evalBExpr]; cases evalExpr e₁ σ <;> cases evalExpr e₂ σ <;> rfl
theorem bnot {b : BExpr} : evalBExpr (.not b) σ = (evalBExpr b σ).bind fun bv => .ok (!bv) := by
  simp only [evalBExpr]; cases evalBExpr b σ <;> rfl
theorem band {b₁ b₂ : BExpr} : evalBExpr (.and b₁ b₂) σ =
    (evalBExpr b₁ σ).bind fun bv => if bv = true then evalBExpr b₂ σ else .ok false := by
  cases h : evalBExpr b₁ σ with
  | error k => simp [evalBExpr, h, bind_error]
  | ok bv => cases bv <;> simp [evalBExpr, h, bind_ok]
theorem bor {b₁ b₂ : BExpr} : evalBExpr (.or b₁ b₂) σ =
    (evalBExpr b₁ σ).bind fun bv => if bv = true then .ok true else evalBExpr b₂ σ := by
  cases h : evalBExpr b₁ σ with
  | error k => simp [evalBExpr, h, bind_error]
  | ok bv => cases bv <;> simp [evalBExpr, h, bind_ok]
theorem exists_ite_ok (c : Prop) [Decidable c] (a : Except ε α) (d : α) :
    (∃ v, (if c then a else .ok d) = .ok v) ↔ (c → ∃ v, a = .ok v) := by split <;> simp_all
theorem and_true_iff (c : Prop) [Decidable c] (b : Bool) :
    ((if c then b else false) = true) ↔ c ∧ b = true := by split <;> simp_all
theorem and_false_iff (c : Prop) [Decidable c] (b : Bool) :
    ((if c then b else false) = false) ↔ ¬ c ∨ b = false := by split <;> simp_all
theorem or_true_iff (c : Prop) [Decidable c] (b : Bool) :
    ((if c then true else b) = true) ↔ c ∨ b = true := by split <;> simp_all
theorem or_false_iff (c : Prop) [Decidable c] (b : Bool) :
    ((if c then true else b) = false) ↔ ¬ c ∧ b = false := by split <;> simp_all

theorem lv_def (x : Var) : σ.lv x = σ.loc x := rfl
theorem gv_def (gx : GVar) : σ.gv gx = σ.glob.vars gx := rfl
theorem arr_def (ga : GAVar) : σ.arr ga = σ.glob.arrs ga := rfl
theorem glob_gv_def (γ : GlobalState) (gx : GVar) : γ.gv gx = γ.vars gx := rfl
theorem glob_arr_def (γ : GlobalState) (ga : GAVar) : γ.arr ga = γ.arrs ga := rfl
theorem updLocal_def (x : Var) (v : Int) : σ.updLocal x v = ⟨σ.glob, upd σ.loc x v⟩ := rfl
theorem updGVar_def (gx : GVar) (v : Int) :
    σ.updGVar gx v = ⟨⟨upd σ.glob.vars gx v, σ.glob.arrs⟩, σ.loc⟩ := rfl
theorem updArr_def (ga : GAVar) (a : List Int) :
    σ.updArr ga a = ⟨⟨σ.glob.vars, upd σ.glob.arrs ga a⟩, σ.loc⟩ := rfl
theorem calleeEntry_def (γ : GlobalState) (proc : Proc) (vs : List Int) :
    calleeEntry γ proc vs = ⟨γ, assignParams proc.params vs⟩ := rfl
theorem assignParams_cons (x : Var) (xs : List Var) (vs : List Int) :
    assignParams (x :: xs) vs = upd (assignParams xs vs.tail) x (vs.headD 0) := by
  cases vs with
  | nil => funext y; cases xs <;> simp [assignParams, upd]
  | cons v vs => rfl
theorem assignParams_nil (vs : List Int) : assignParams [] vs = fun _ => 0 := by
  cases vs <;> rfl
theorem state_ok (s : State) : (Exit.ok s).state = s := rfl
theorem state_ret (mv : Option Int) (s : State) : (Exit.ret mv s).state = s := rfl
theorem retVal_ok (s : State) : (Exit.ok s).retVal = none := rfl
theorem retVal_ret (mv : Option Int) (s : State) : (Exit.ret mv s).retVal = mv := rfl
theorem onOk_ok {M : Assn} {Q : Exit → Prop} {s : State} : onOk M Q (.ok s) = M s := rfl
theorem onOk_ret {M : Assn} {Q : Exit → Prop} {mv : Option Int} {s : State} :
    onOk M Q (.ret mv s) = Q (.ret mv s) := rfl

variable {pre : InitialState → Prop} {i : InitialState} {s : State} {v : Int}
theorem returning_pre {post : InitialState → Int → GlobalState → Prop} :
    (Contract.returning pre post).pre = pre := rfl
theorem returning_some {post : InitialState → Int → GlobalState → Prop} :
    (Contract.returning pre post).post i (.ret (some v) s) = post i v s.glob := rfl
theorem returning_none {post : InitialState → Int → GlobalState → Prop} :
    (Contract.returning pre post).post i (.ret none s) = False := rfl
theorem returning_ok {post : InitialState → Int → GlobalState → Prop} :
    (Contract.returning pre post).post i (.ok s) = False := rfl
theorem void_pre {post : InitialState → GlobalState → Prop} :
    (Contract.void pre post).pre = pre := rfl
theorem void_ok {post : InitialState → GlobalState → Prop} :
    (Contract.void pre post).post i (.ok s) = post i s.glob := rfl
theorem void_none {post : InitialState → GlobalState → Prop} :
    (Contract.void pre post).post i (.ret none s) = post i s.glob := rfl
theorem void_some {post : InitialState → GlobalState → Prop} :
    (Contract.void pre post).post i (.ret (some v) s) = False := rfl

end Eval

/-- Evaluation by `Eval`'s equations and `LHL.Lib.Data` (both in the opsem scope). -/
macro "opsem_eval" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Eval.bind_ok, Eval.bind_error, Eval.ite_bind, Eval.ite_ok,
      Eval.ite_error_right_eq_ok, Eval.ite_error_left_eq_ok, Eval.exists_ite_ok, Eval.lit, Eval.lvar, Eval.gvar,
      Eval.aread, Eval.intBinop, Eval.intUnop, Eval.args_nil, Eval.args_cons, Eval.tt, Eval.ff,
      Eval.intCmp, Eval.bnot, Eval.band, Eval.bor, Eval.and_true_iff, Eval.and_false_iff,
      Eval.or_true_iff, Eval.or_false_iff, Eval.lv_def, Eval.gv_def, Eval.arr_def,
      Eval.glob_gv_def, Eval.glob_arr_def, Eval.updLocal_def, Eval.updGVar_def, Eval.updArr_def,
      Eval.calleeEntry_def, Eval.assignParams_cons, Eval.assignParams_nil, Eval.state_ok,
      Eval.state_ret, Eval.retVal_ok, Eval.retVal_ret, Eval.onOk_ok, Eval.onOk_ret,
      LHL.Expr.ofNat_def, LHL.Expr.neg_def, LHL.Expr.add_def, LHL.Expr.sub_def, LHL.Expr.mul_def,
      LHL.Expr.div_def, LHL.Expr.mod_def,
      LHL.Lib.upd_apply, LHL.Lib.intBinop_add, LHL.Lib.intBinop_sub, LHL.Lib.intBinop_mul,
      LHL.Lib.intBinop_div, LHL.Lib.intBinop_mod, LHL.Lib.intUnop_neg, LHL.Lib.intCmp_eq,
      LHL.Lib.intCmp_ne, LHL.Lib.intCmp_lt, LHL.Lib.intCmp_le, LHL.Lib.intCmp_gt,
      LHL.Lib.intCmp_ge, List.getD_eq_getElem?_getD, LHL.Lib.getD_set, LHL.Lib.set_getD_self,
      LHL.Lib.getD_nil, LHL.Lib.getD_cons_zero, LHL.Lib.getD_cons_succ, LHL.Lib.toNat_natCast,
      Eval.returning_pre, Eval.returning_some, Eval.returning_none, Eval.returning_ok,
      Eval.void_pre, Eval.void_ok, Eval.void_none, Eval.void_some,
      LHL.Var.mk.injEq, LHL.GVar.mk.injEq, LHL.GAVar.mk.injEq, LHL.PName.mk.injEq,
      Except.ok.injEq, Except.error.injEq, List.cons.injEq, List.length_set, List.tail_cons,
      List.tail_nil, List.headD_cons, List.headD_nil, decide_eq_true_eq, decide_eq_false_iff_not,
      decide_true, decide_false, decide_not, Bool.not_eq_true', Bool.not_eq_false', Bool.not_true,
      Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, ne_eq,
      not_true_eq_false, not_false_eq_true, Decidable.not_not, true_and, and_true, false_and,
      and_false, true_or, or_true, false_or, or_false, true_implies, false_implies, implies_true,
      imp_self, forall_const, exists_eq, exists_eq', exists_const, exists_prop, exists_and_left,
      exists_and_right, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right',
      Option.some.injEq, ite_true, ite_false, ite_self, Int.not_le, Int.not_lt, Int.le_refl,
      Int.lt_irrefl, and_self, or_self, and_assoc, ↓reduceIte, ↓reduceDIte, String.reduceEq, reduceCtorEq,
      Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceNeg,
      Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, Int.reduceNe,
      Int.reduceToNat, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLT] $[$loc]?)

/-- `opsem_eval` with `omega` deciding the conditions of `if`s (array bounds, divisors). -/
macro "opsem_eval_omega" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := omega) only [Eval.bind_ok, Eval.bind_error, Eval.ite_bind, Eval.ite_ok,
      Eval.ite_error_right_eq_ok, Eval.ite_error_left_eq_ok, Eval.exists_ite_ok, Eval.lit, Eval.lvar, Eval.gvar,
      Eval.aread, Eval.intBinop, Eval.intUnop, Eval.args_nil, Eval.args_cons, Eval.tt, Eval.ff,
      Eval.intCmp, Eval.bnot, Eval.band, Eval.bor, Eval.and_true_iff, Eval.and_false_iff,
      Eval.or_true_iff, Eval.or_false_iff, Eval.lv_def, Eval.gv_def, Eval.arr_def,
      Eval.glob_gv_def, Eval.glob_arr_def, Eval.updLocal_def, Eval.updGVar_def, Eval.updArr_def,
      Eval.calleeEntry_def, Eval.assignParams_cons, Eval.assignParams_nil, Eval.state_ok,
      Eval.state_ret, Eval.retVal_ok, Eval.retVal_ret, Eval.onOk_ok, Eval.onOk_ret,
      LHL.Expr.ofNat_def, LHL.Expr.neg_def, LHL.Expr.add_def, LHL.Expr.sub_def, LHL.Expr.mul_def,
      LHL.Expr.div_def, LHL.Expr.mod_def,
      LHL.Lib.upd_apply, LHL.Lib.intBinop_add, LHL.Lib.intBinop_sub, LHL.Lib.intBinop_mul,
      LHL.Lib.intBinop_div, LHL.Lib.intBinop_mod, LHL.Lib.intUnop_neg, LHL.Lib.intCmp_eq,
      LHL.Lib.intCmp_ne, LHL.Lib.intCmp_lt, LHL.Lib.intCmp_le, LHL.Lib.intCmp_gt,
      LHL.Lib.intCmp_ge, List.getD_eq_getElem?_getD, LHL.Lib.getD_set, LHL.Lib.set_getD_self,
      LHL.Lib.getD_nil, LHL.Lib.getD_cons_zero, LHL.Lib.getD_cons_succ, LHL.Lib.toNat_natCast,
      Eval.returning_pre, Eval.returning_some, Eval.returning_none, Eval.returning_ok,
      Eval.void_pre, Eval.void_ok, Eval.void_none, Eval.void_some,
      LHL.Var.mk.injEq, LHL.GVar.mk.injEq, LHL.GAVar.mk.injEq, LHL.PName.mk.injEq,
      Except.ok.injEq, Except.error.injEq, List.cons.injEq, List.length_set, List.tail_cons,
      List.tail_nil, List.headD_cons, List.headD_nil, decide_eq_true_eq, decide_eq_false_iff_not,
      decide_true, decide_false, decide_not, Bool.not_eq_true', Bool.not_eq_false', Bool.not_true,
      Bool.not_false, Bool.true_eq_false, Bool.false_eq_true, eq_self_iff_true, ne_eq,
      not_true_eq_false, not_false_eq_true, Decidable.not_not, true_and, and_true, false_and,
      and_false, true_or, or_true, false_or, or_false, true_implies, false_implies, implies_true,
      imp_self, forall_const, exists_eq, exists_eq', exists_const, exists_prop, exists_and_left,
      exists_and_right, exists_eq_left, exists_eq_right, exists_eq_left', exists_eq_right',
      Option.some.injEq, ite_true, ite_false, ite_self, Int.not_le, Int.not_lt, Int.le_refl,
      Int.lt_irrefl, and_self, or_self, and_assoc, ↓reduceIte, ↓reduceDIte, String.reduceEq, reduceCtorEq,
      Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceMod, Int.reduceNeg,
      Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceEq, Int.reduceNe,
      Int.reduceToNat, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLT] $[$loc]?)

/-! ## Contract tables from a certificate -/

/-- The contract listed for `p`, first entry first. -/
def specOf : List (PName × Contract) → PName → Option Contract
  | [], _ => none
  | (p', s) :: t, p => if p' = p then some s else specOf t p

/-- The table of a list of contracts: a listed procedure's contract with the arity check; an
    unlisted procedure cannot be called. -/
def specContracts (F : ProcTable) (specs : List (PName × Contract)) : PName → Contract := fun p =>
  match specOf specs p with
  | some s => ⟨fun i => (∀ proc, F p = some proc → i.2.length = proc.params.length) ∧ s.pre i, s.post⟩
  | none => ⟨fun _ => False, fun _ _ => False⟩

/-- A procedure's body derives `s` from every entry `ProcHolds` quantifies over. -/
def ProcSD (Γ : PName → Contract) (s : Contract) (F : ProcTable) (p : PName) : Prop :=
  ∃ proc, F p = some proc ∧ ∀ i : InitialState, i.2.length = proc.params.length → s.pre i →
    SafeD F Γ proc.body (s.post i) (calleeEntry i.1 proc i.2)

/-- `main`'s body derives the postcondition from every admitted entry state. -/
def ProgramSD (Γ : PName → Contract) (s : Spec) (prog : Program) : Prop :=
  ∃ proc, findProc prog.procs prog.main = some proc ∧ ∀ σ₀, IsEntryState prog σ₀ → s.pre σ₀ →
    SafeD prog.table Γ proc.body (s.post σ₀) σ₀

section
variable {F : ProcTable} {specs : List (PName × Contract)}

theorem specContracts_valid (h : ∀ p s, specOf specs p = some s → ProcSD (specContracts F specs) s F p) :
    Valid F (specContracts F specs) := by
  intro p proc i hp hpre
  cases hs : specOf specs p with
  | none => simp only [specContracts, hs] at hpre
  | some s =>
      simp only [specContracts, hs] at hpre ⊢
      obtain ⟨proc', hp', hb⟩ := h p s hs
      rw [hp] at hp'; cases hp'
      exact hb i (hpre.1 proc hp) hpre.2

-- @tg: implements:: [[openspec:lh-opsem#Recursive calls by contract in opsem]]
/-- **Recursion**: every listed contract holds once each body derives it under the table. -/
theorem procHolds_of_bodies (h : ∀ p s, specOf specs p = some s → ProcSD (specContracts F specs) s F p)
    {p : PName} {s : Contract} (hs : specOf specs p = some s) : ProcHolds s F p := by
  obtain ⟨proc, hp, hb⟩ := h p s hs
  exact ⟨proc, hp, fun i hlen hpre => safe_of (specContracts_valid h) (hb i hlen hpre)⟩

/-- **`LHL.Holds`** from the bodies' derivations and `main`'s. -/
theorem holds_of_specs {prog : Program} {specs : List (PName × Contract)}
    (h : ∀ p s, specOf specs p = some s → ProcSD (specContracts prog.table specs) s prog.table p)
    {sp : Spec} (hmain : ProgramSD (specContracts prog.table specs) sp prog) : Holds sp prog := by
  obtain ⟨proc, hp, hd⟩ := hmain
  exact ⟨proc, hp, fun σ₀ he hpre => safe_of (specContracts_valid h) (hd σ₀ he hpre)⟩

private theorem pre_of {p : PName} {s : Contract} {proc : Proc} {i : InitialState}
    (hs : specOf specs p = some s) (hp : F p = some proc) (hlen : i.2.length = proc.params.length)
    (hpre : s.pre i) : (specContracts F specs p).pre i := by
  simp only [specContracts, hs]
  exact ⟨fun proc' hp' => by rw [hp] at hp'; cases hp'; exact hlen, hpre⟩

private theorem post_of {p : PName} {s : Contract} (hs : specOf specs p = some s) :
    (specContracts F specs p).post = s.post := by
  simp only [specContracts, hs]

theorem SafeD.lcall_returning {x : Var} {p : PName} {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {args : List Expr} {vs : List Int}
    {proc : Proc} {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some (.returning pre post)) (ha : evalArgs args σ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (σ.glob, vs))
    (h : ∀ v γ', post (σ.glob, vs) v γ' → Q (.ok { glob := γ', loc := upd σ.loc x v })) :
    SafeD F (specContracts F specs) (.lcall x p args) Q σ :=
  .lcall ha hp (pre_of hs hp hlen hpre) fun e he => by
    rw [post_of hs] at he
    match e, he with
    | .ret (some v) σ', he => exact ⟨v, rfl, h v σ'.glob he⟩

theorem SafeD.call_returning {p : PName} {pre : InitialState → Prop}
    {post : InitialState → Int → GlobalState → Prop} {args : List Expr} {vs : List Int}
    {proc : Proc} {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some (.returning pre post)) (ha : evalArgs args σ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (σ.glob, vs))
    (h : ∀ v γ', post (σ.glob, vs) v γ' → Q (.ok { glob := γ', loc := σ.loc })) :
    SafeD F (specContracts F specs) (.call p args) Q σ :=
  .call ha hp (pre_of hs hp hlen hpre) fun e he => by
    rw [post_of hs] at he
    match e, he with
    | .ret (some v) σ', he => exact h v σ'.glob he

theorem SafeD.call_void {p : PName} {pre : InitialState → Prop}
    {post : InitialState → GlobalState → Prop} {args : List Expr} {vs : List Int}
    {proc : Proc} {Q : Exit → Prop} {σ : State}
    (hs : specOf specs p = some (.void pre post)) (ha : evalArgs args σ = .ok vs)
    (hp : F p = some proc) (hlen : vs.length = proc.params.length) (hpre : pre (σ.glob, vs))
    (h : ∀ γ', post (σ.glob, vs) γ' → Q (.ok { glob := γ', loc := σ.loc })) :
    SafeD F (specContracts F specs) (.call p args) Q σ :=
  .call ha hp (pre_of hs hp hlen hpre) fun e he => by
    rw [post_of hs] at he
    match e, he with
    | .ok σ', he => exact h σ'.glob he
    | .ret none σ', he => exact h σ'.glob he

end

end LambdaHoare.Opsem
