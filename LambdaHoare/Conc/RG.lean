import LambdaHoare.Conc.Cert
import LambdaHoare.Conc.Refute
import LHLConc.RG.Tactic

/-!
# `lh_rg`: rely-guarantee proof terms (M6b)

`lh_rg (cert := c)` proves `LHL.Conc.RG.ProgramProvable spec prog`. It takes the ghost type,
contract table, rely, guarantee and entry assertion from the certificate `c`, then ELPI
(`elpi/lh_conc_rg.elpi`) writes the script that applies LHL's rely-guarantee rules backwards,
node by node, with the certificate's annotations put in place by `lh_rg_ann`. What the rules
leave (stability, evaluation, guarantee, implication) goes to the closer: the certificate's hint
lemmas, then `simp` with the state views unfolded, then `omega`. A goal nothing closes stops
the proof at its node, naming the rule, the node's pre-order index and the certificate field
(`docs/lh/conc-rg.md`). `Triple`, `SafeN`, `StepSafe`, `CStep` and `BigStep` are never unfolded.
-/

namespace LambdaHoare.Conc

open LHL LHL.Conc LHL.Conc.RG

elpi_program lh_rg
elpi_accumulate lh_rg lp%{ accumulate lean. }%
elpi_accumulate lh_rg file "../../elpi/lh_ast.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_reflect.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_eval.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_bigstep.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_show.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_reify.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_search.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_conc.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_conc_search.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_conc_rg.elpi"

section Rules

variable {Gh : Type} {F : ProcTable} {Γ : RGTable Gh} {Rl Gu : Act Gh}
  {P Q I : GAssn Gh} {R : Option Int → GAssn Gh}

/-- `Triple.ite` with the branch preconditions `P ∧ b` and `P ∧ ¬b` (stable when `b` reads
    only locals). -/
theorem ite_dflt {b : BExpr} {C₁ C₂ : CCmd} (hP : Stable Rl P)
    (hb : ∀ g σ, P g σ → ∃ bv, evalBExpr b σ = .ok bv)
    (h₁ : Triple F Γ Rl Gu (fun g σ => P g σ ∧ evalBExpr b σ = .ok true) C₁ Q R)
    (h₂ : Triple F Γ Rl Gu (fun g σ => P g σ ∧ evalBExpr b σ = .ok false) C₂ Q R) :
    Triple F Γ Rl Gu P (.ite b C₁ C₂) Q R :=
  Triple.ite hP (fun g σ hp => by
    obtain ⟨bv, hv⟩ := hb g σ hp
    exact ⟨bv, hv, fun h => ⟨hp, h ▸ hv⟩, fun h => ⟨hp, h ▸ hv⟩⟩) h₁ h₂

/-- `Triple.whileDo` with the body precondition `I ∧ b` and the exit `I ∧ ¬b → Q`. -/
theorem while_dflt {b : BExpr} {C : CCmd} (hI : Stable Rl I)
    (hb : ∀ g σ, I g σ → ∃ bv, evalBExpr b σ = .ok bv)
    (hex : ∀ g σ, I g σ → evalBExpr b σ = .ok false → Q g σ)
    (hc : Triple F Γ Rl Gu (fun g σ => I g σ ∧ evalBExpr b σ = .ok true) C I R) :
    Triple F Γ Rl Gu I (.whileDo b C) Q R :=
  Triple.whileDo hI (fun g σ hi => by
    obtain ⟨bv, hv⟩ := hb g σ hi
    exact ⟨bv, hv, fun h => ⟨hi, h ▸ hv⟩, fun h => hex g σ hi (h ▸ hv)⟩) hc

/-- The weakest precondition of `gx := e` for `Q`, the ghost moving by `gh`. -/
def wpG (Gu : Act Gh) (gh : Gh → State → Gh) (gx : GVar) (e : Expr) (Q : GAssn Gh) : GAssn Gh :=
  fun g σ => ∃ v, evalExpr e σ = .ok v ∧
    Guar Gu g σ (gh g σ) (σ.updGVar gx v) ∧ Q (gh g σ) (σ.updGVar gx v)

/-- The weakest precondition of `x := e` for `Q`, the ghost moving by `gh`. -/
def wpL (Gu : Act Gh) (gh : Gh → State → Gh) (x : Var) (e : Expr) (Q : GAssn Gh) : GAssn Gh :=
  fun g σ => ∃ v, evalExpr e σ = .ok v ∧
    Guar Gu g σ (gh g σ) (σ.updLocal x v) ∧ Q (gh g σ) (σ.updLocal x v)

/-- `Triple.gassign` at its weakest precondition: a `seq` before it needs no cut. -/
theorem gassign_wp {gx : GVar} {e : Expr} (gh : Gh → State → Gh)
    (hP : Stable Rl (wpG Gu gh gx e Q)) :
    Triple F Γ Rl Gu (wpG Gu gh gx e Q) (.basic (.gassign gx e)) Q R :=
  Triple.gassign hP fun g σ ⟨v, hv, hg, hq⟩ => ⟨v, hv, gh g σ, hg, hq⟩

/-- `Triple.lassign` at its weakest precondition. -/
theorem lassign_wp {x : Var} {e : Expr} (gh : Gh → State → Gh)
    (hP : Stable Rl (wpL Gu gh x e Q)) :
    Triple F Γ Rl Gu (wpL Gu gh x e Q) (.basic (.lassign x e)) Q R :=
  Triple.lassign hP fun g σ ⟨v, hv, hg, hq⟩ => ⟨v, hv, gh g σ, hg, hq⟩

/-- `Triple.skip` at its weakest precondition. -/
theorem skip_wp (hP : Stable Rl Q) : Triple F Γ Rl Gu Q (.basic .skip) Q R :=
  Triple.skip hP fun _ _ h => h

end Rules

/-- The closer's fixed part: order on actions, the identity guarantee, stability by LHL's
    lemmas, then `simp` with the state views and the given definitions unfolded, then `omega`. -/
syntax "lh_rg_close_core" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| lh_rg_close_core $[[$ls,*]]?) => do
    let ls : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) :=
      match ls with | some l => l.getElems | none => #[]
    `(tactic| first
      | done | trivial | assumption
      | exact Stable.bot | exact Stable.const _ | exact Stable.loc
      | exact Act.le_refl _
      | (simp only [Act.sup_le_iff, Act.le_inf_iff, Act.bot_le, Act.le_top, Act.le_refl, and_true,
          true_and, and_self]; done)
      | exact Or.inl ⟨rfl, rfl⟩
      | (refine Or.inr ?_; rg_simp [$ls,*]; done)
      | (intros; rg_simp [$ls,*] at *; done)
      | (intros; rg_simp [$ls,*] at *; omega)
      | (intros; simp_all [State.withGlob, State.updLocal, State.updGVar, State.updArr, upd, $ls,*]; done)
      | (intro _ σ _ γ' h hr; rg_simp [$ls,*] at h hr ⊢; simp_all; done)
      | (intros; simp only [$ls,*] at *; simp_all; done)
      | (intros; simp only [$ls,*] at *; simp_all; omega)
      | (refine Or.inr ?_; simp only [$ls,*] at *; simp_all; done)
      | (refine Or.inr ?_; simp only [$ls,*] at *; simp_all; omega))

open Lean Meta Elab Tactic

/-- `lh_rg_stuck rule node field`: the goal no closer proved; fails naming the node. -/
syntax (name := lhRgStuck) "lh_rg_stuck " str num str : tactic

@[tactic lhRgStuck] def evalLhRgStuck : Tactic := fun stx => do
  let rule := stx[1].isStrLit?.getD ""
  let node := stx[2].isNatLit?.getD 0
  let field := stx[3].isStrLit?.getD ""
  let g ← getMainGoal
  throwError m!"lh_rg: {rule} at node {node} left a goal the closer does not prove" ++
    m!"\n  goal:  {← g.getType}" ++
    m!"\n  certificate field: {field} (or a hint lemma in `hints`)" ++
    m!"\n  doc:   docs/lh/conc-rg.md#reading-a-failure"

/-- `lh_rg (cert := c)`: see the module doc. -/
syntax (name := lhRg) "lh_rg" "(" &"cert" " := " ident ")" : tactic

-- @tg: implements:: [[openspec:lh-conc#Rely-guarantee proof terms]]
@[tactic lhRg] unsafe def evalLhRg : Tactic := fun stx => do
  let c ← realizeGlobalConstNoOverloadWithInfo stx[4]
  let goal ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← goal.getType))
  let some p := (tgt.getArg! 1 |>.constName?) <|> (tgt.getAppArgs.back?.bind (·.constName?))
    | throwError "lh_rg: the goal is not `ProgramProvable spec prog` with a named program: {tgt}"
  let flds ← Cert.ctorArgs (mkConst c)
  -- annotations present, read under a fresh entry state
  let (anns, nThreads, nInvs, hints) ← withLocalDeclD `σ₀ (mkConst ``LHL.State) fun σ₀ => do
    let mut anns : Array String := #[]
    for (fld, tag) in [("cuts", "cut"), ("ghosts", "ghost"), ("branches", "branch")] do
      for e in ← Cert.fieldList c fld σ₀ do
        let i ← Cert.natLit (← Cert.ctorArgs e)[0]!
        anns := anns.push s!"(ann \"{tag}\" {i})"
    let nT := (← Cert.fieldList c "threads" σ₀).length
    let nI := (← Cert.fieldList c "invs" σ₀).length
    let hints ← Cert.listElems flds[11]!
    let hints ← hints.mapM fun h => do
      pure (toString (← evalExpr Name (mkConst ``Name) (← instantiateMVars h)))
    return (anns, nT, nI, hints)
  let q := s!"lh.rg.main \{\{{p}}} \"{c}\" [{", ".intercalate anns.toList}] Out"
  let out ← match (← Elpi.query lh_rg q LambdaHoare.Refute.searchSteps).head? with
    | some (.ok sol) => match (sol.get? "Out" : Option String) with
      | some s => pure s
      | none => throwError "lh_rg: no script"
    | some (.error e) => throwError "lh_rg: {e}"
    | none => throwError "lh_rg: no rule applies to the program {p}"
  let lines := out.splitOn "\n"
  let nPar := lines[0]!.toNat!
  let nLoop := lines[1]!.toNat!
  if nThreads != 2 * nPar then
    throwError m!"lh_rg: Triple.par needs two thread specs per par node: the program has {nPar} " ++
      m!"par node(s), so {2 * nPar} thread specs are expected, and the certificate gives {nThreads}" ++
      m!"\n  certificate field: threads\n  doc:   docs/lh/conc-rg.md#certificates"
  if nInvs != nLoop then
    throwError m!"lh_rg: Triple.whileDo needs one invariant per loop: the program has {nLoop} loop(s) " ++
      m!"and the certificate gives {nInvs}\n  certificate field: invs\n  doc:   docs/lh/conc-rg.md#certificates"
  let hintIds := ", ".intercalate hints
  let env ← getEnv
  let thms := hints.filter fun h => match env.find? h.toName with
    | some (.thmInfo _) => true
    | _ => false
  let exacts := String.join (thms.map fun h => s!"exact {h} | ")
  let closer := s!"(first | {exacts}lh_rg_close_core [LambdaHoare.Conc.wpG, LambdaHoare.Conc.wpL, {hintIds}])"
  let body := "\n".intercalate (lines.drop 2) |>.replace "lh_rg_close" closer
  let body := body.replace s!"{closer}_core" "lh_rg_close_core"
  let indented := "\n".intercalate ((body.splitOn "\n").map ("  " ++ ·))
  let ghE ← Term.exprToSyntax flds[0]!
  let tabE ← Term.exprToSyntax flds[1]!
  let relyE ← Term.exprToSyntax flds[2]!
  let guarE ← Term.exprToSyntax flds[3]!
  let preE ← Term.exprToSyntax flds[4]!
  let initE ← Term.exprToSyntax flds[5]!
  evalTactic (← `(tactic| refine ⟨$ghE, $tabE, $relyE, $guarE, $preE, ?valid, ?init, ?main⟩))
  let script := s!"case valid => first | exact LHL.Conc.RG.Valid.empty | {exacts}fail \"lh_rg: no proof of Valid\"\n" ++
    s!"case init => intro σ₀ hE hpre; exact ⟨(rg_ann% {c} init 0 σ₀), by {closer}⟩\n" ++
    s!"case main =>\n  intro σ₀ hE hpre\n{indented}"
  let _ := initE
  let src := "by\n" ++ "\n".intercalate ((script.splitOn "\n").map ("  " ++ ·))
  match Parser.runParserCategory (← getEnv) `term src with
  | .ok s => evalTactic s[1]
  | .error e => throwError "lh_rg: the script does not parse: {e}\n{script}"

end LambdaHoare.Conc
