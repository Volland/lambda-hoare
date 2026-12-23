import LambdaHoare.Conc.Cert
import LambdaHoare.Conc.Refute
import LambdaHoare.Region.ConcRG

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
elpi_accumulate lh_rg file "../../elpi/lh_conc_dom.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_conc.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_conc_search.elpi"
elpi_accumulate lh_rg file "../../elpi/lh_conc_rg.elpi"

open Lean Meta Elab Tactic

/-- `lh_rg_stuck rule node field`: the goal no closer proved; fails naming the node. -/
syntax (name := lhRgStuck) "lh_rg_stuck " str num str : tactic

@[tactic lhRgStuck] def evalLhRgStuck : Tactic := fun stx => do
  let rule := stx[1].isStrLit?.getD ""
  let node := stx[2].isNatLit?.getD 0
  let field := stx[3].isStrLit?.getD ""
  let g ← getMainGoal
  g.withContext do
  throwError m!"lh_rg: {rule} at node {node} left a goal the closer does not prove" ++
    m!"\n  goal:  {← instantiateMVars (← g.getType)}" ++
    m!"\n  certificate field: {field} (or a hint lemma in `hints`)" ++
    m!"\n  doc:   docs/lh/conc-rg.md#reading-a-failure"

/-- `lh_rg (cert := c)`: see the module doc. -/
syntax (name := lhRg) "lh_rg" "(" &"cert" " := " ident ")" : tactic

/-- The script `lh_rg` runs for the certificate `c` on the main goal, after
    `refine ⟨Gh, table, rely, guar, pre, ?valid, ?init, ?main⟩` with the certificate's fields
    (returned): the text of a `by` block. -/
unsafe def rgScript (c : Name) : TacticM (Array Lean.Expr × String) := do
  let goal ← getMainGoal
  let tgt ← whnfR (← instantiateMVars (← goal.getType))
  let some p := (tgt.getArg! 1 |>.constName?) <|> (tgt.getAppArgs.back?.bind (·.constName?))
    | throwError "lh_rg: the goal is not `ProgramProvable spec prog` with a named program: {tgt}"
  let flds ← Cert.ctorArgs (mkConst c)
  -- annotations present, read under a fresh entry state
  let (anns, nThreads, nInvs, hints) ← withLocalDeclD `σ₀ (mkConst ``LHL.State) fun σ₀ => do
    let mut anns : Array String := #[]
    for u in ← Cert.listElems flds[12]! do
      let i ← Cert.natLit (← Cert.ctorArgs u)[0]!
      let n ← evalExpr Name (mkConst ``Name) (← instantiateMVars (← Cert.ctorArgs u)[1]!)
      anns := anns.push s!"(use {i} \"{n}\")"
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
  let out ← match (← Elpi.query lh_rg q LambdaHoare.Conc.Common.searchSteps).head? with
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
  let exacts := String.join (thms.map fun h => s!"exact {h} | exact {h} ‹_› | ")
  let closer := s!"(first | {exacts}lh_rg_close_core [LambdaHoare.Region.wpG, LambdaHoare.Region.wpL, {hintIds}])"
  let body := "\n".intercalate (lines.drop 2) |>.replace "lh_rg_close" closer
  let body := body.replace s!"{closer}_core" "lh_rg_close_core"
  let indented := "\n".intercalate ((body.splitOn "\n").map ("  " ++ ·))
  let script := s!"case valid => first | exact LHL.Conc.RG.Valid.empty | {exacts}fail \"lh_rg: no proof of Valid\"\n" ++
    s!"case init => intro σ₀ hE hpre; exact ⟨(rg_ann% {c} init 0 σ₀), by {closer}⟩\n" ++
    s!"case main =>\n  intro σ₀ hE hpre\n{indented}"
  return (flds, "by\n" ++ "\n".intercalate ((script.splitOn "\n").map ("  " ++ ·)))

/-- Run a `by` block's text on the main goal. -/
def runScript (src : String) : TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `term src with
  | .ok s => evalTactic s[1]
  | .error e => throwError "lh_rg: the script does not parse: {e}\n{src}"

/-- `refine` the certificate's fields into `ProgramProvable`'s existential. -/
def refineFields (flds : Array Lean.Expr) : TacticM Unit := do
  let ghE ← Term.exprToSyntax flds[0]!
  let tabE ← Term.exprToSyntax flds[1]!
  let relyE ← Term.exprToSyntax flds[2]!
  let guarE ← Term.exprToSyntax flds[3]!
  let preE ← Term.exprToSyntax flds[4]!
  evalTactic (← `(tactic| refine ⟨$ghE, $tabE, $relyE, $guarE, $preE, ?valid, ?init, ?main⟩))

-- @tg: implements:: [[openspec:lh-conc#Rely-guarantee proof terms]]
@[tactic lhRg] unsafe def evalLhRg : Tactic := fun stx => do
  let c ← realizeGlobalConstNoOverloadWithInfo stx[4]
  let (flds, src) ← rgScript c
  refineFields flds
  runScript src

/-- `#lh_rg_nodes P`: the nodes of `P.main` in pre-order, the indices certificates use. -/
syntax (name := lhRgNodes) "#lh_rg_nodes " ident : command

@[command_elab lhRgNodes] unsafe def elabLhRgNodes : Command.CommandElab := fun stx =>
  Command.liftTermElabM do
    let p ← realizeGlobalConstNoOverloadWithInfo stx[1]
    match (← Elpi.query lh_rg s!"lh.rg.nodes.main \{\{{p}}} Out" LambdaHoare.Conc.Common.searchSteps).head? with
    | some (.ok sol) => logInfo m!"{(sol.get? "Out" : Option String).getD ""}"
    | some (.error e) => throwError "#lh_rg_nodes: {e}"
    | none => throwError "#lh_rg_nodes: {p} is not a concurrent program the mirror reads"

end LambdaHoare.Conc
