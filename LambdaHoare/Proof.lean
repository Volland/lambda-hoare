import LambdaHoare.Cert
import LambdaHoare.Exec
import LHL.WP.WPHelpers
import LHL.Hoare.HoareHelpers

/-!
# The proof layer's Lean side

`lh_wp` and `lh_hoare` (`LambdaHoare/WP.lean`, `LambdaHoare/Hoare.lean`) split a task statement
`ProgramProvable S P` into one goal per procedure body (`programProvable_of_specs`), and close each
body goal with a term built in ELPI (`elpi/lh_wp.elpi`, `elpi/lh_hoare.elpi`):

1. the body goal's entry state, postcondition, the certificate's invariants and contract parts are
   bound to local definitions (`lh_s0`, `lh_Q`, `lh_inv_<p>_<k>`, `lh_pre_<p>`, `lh_post_<p>`),
   so the source ELPI prints names them and certificate content enters the term once, inlined;
2. ELPI reflects the procedure body from the program and prints the derivation as Lean source,
   every obligation it could not discharge by reduction a hole `?_`;
3. the source is elaborated against the goal (checked like any term: a rejection means the clause
   is wrong), and each hole is a residual goal, closed by the method's fixed tactic list.

The deviation from building the term with `{{ }}` quotations in ELPI (D-M3-1) is the one M2 made:
the term elaborates in this context, where the auxiliary definitions it needs exist.
-/

namespace LambdaHoare.Proof

open Lean Meta Elab Tactic LambdaHoare.Cert

-- @tg: implements:: [[openspec:lh-proof-layer#ELPI builds the proof term]]

open Elpi.Cmd

elpi_program lh_proof
elpi_accumulate lh_proof lp%{ accumulate lean. }%
elpi_accumulate lh_proof file "../elpi/lh_ast.elpi"
elpi_accumulate lh_proof file "../elpi/lh_reflect.elpi"
elpi_accumulate lh_proof file "../elpi/lh_assn.elpi"
elpi_accumulate lh_proof file "../elpi/lh_cert.elpi"
elpi_accumulate lh_proof file "../elpi/lh_wp.elpi"
elpi_accumulate lh_proof file "../elpi/lh_hoare.elpi"

register_option lh.print_term : Bool := {
  defValue := false
  descr := "print the proof term lh_wp / lh_hoare build in ELPI"
}

register_option lh.errors.json : Bool := {
  defValue := false
  descr := "print lh_wp / lh_hoare failures as one JSON object"
}

initialize registerTraceClass `lh.proof

def strLit (s : String) : String := (repr s).pretty

/-- A method: its tactic name, arm, LHL namespace and residual tactics. -/
structure Method where
  tactic : String
  arm : String
  /-- The fixed residual list, tried in order; each must close the goal. -/
  residual : List String
  /-- The method's own simp set on every hypothesis, before the list (`wp_eval at *`). -/
  normalize : String
  /-- The ELPI query predicate for a body. -/
  query : String
  /-- The rule a residual goal belongs to, for errors. -/
  doc : String
  /-- The task statement and the lemma splitting it per procedure. -/
  stmt : Name
  ofSpecs : Name
  /-- A body goal's entry state and postcondition, and its type rebuilt over two locals. -/
  parts : Expr → MetaM (Expr × Expr × (Expr → Expr → Expr))

/-- Statistics of one run, for `bench/run_m3.py` (trace `lh.proof`). -/
structure Stats where
  bodies : Nat := 0
  residuals : Nat := 0
  closedBy : Array (String × Nat) := #[]
  inferred : Array (String × Nat) := #[]
  termChars : Nat := 0

/-- The local definitions a body's term refers to. -/
structure Locals where
  names : Array Name := #[]

/-- `let n : ty := v` in the goal's context; returns the new goal and the local. -/
def defineLocal (g : MVarId) (n : Name) (ty v : Expr) : MetaM (MVarId × FVarId) := do
  let g ← g.define n ty v
  let (fv, g) ← g.intro1P
  return (g, fv)

/-- Parse Lean source as a term. -/
def parseTerm (src : String) : TacticM Syntax := do
  match Parser.runParserCategory (← getEnv) `term src with
  | .ok s => pure s
  | .error e => throwError "lh: cannot parse the built term: {e}\n{src}"

/-- Parse and run a tactic script on the main goal. -/
def runTac (src : String) : TacticM Unit := do
  match Parser.runParserCategory (← getEnv) `tactic s!"({src})" with
  | .ok s => evalTactic s
  | .error e => throwError "lh: cannot parse tactic {src}: {e}"

/-- Try `tac` on `g` alone; `true` when it closes it (state restored otherwise). -/
def closes (g : MVarId) (tac : String) : TacticM Bool := do
  let s ← saveState
  try
    setGoals [g]
    runTac tac
    if (← getUnsolvedGoals).isEmpty then return true
    s.restore; return false
  catch _ => s.restore; return false

/-- The body goal `WpD F Γ c Q σ` or `HoareP F Γ P c Q`: its parts. -/
def goalParts (g : MVarId) : MetaM (Name × Array Expr) := do
  let t ← whnfR (← instantiateMVars (← g.getType))
  return (t.getAppFn.constName?.getD .anonymous, t.getAppArgs)

/-- A sanitized identifier part for a procedure name. -/
def idPart (s : String) : String :=
  String.ofList (s.toList.map fun c => if c.isAlphanum then c else '_')

/-- The program's and spec's own definitions (in their namespace), for unfolding in residual
    goals. -/
def ownDefs (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out : Array Name := #[]
  for n in e.getUsedConstants do
    let pre := n.getPrefix
    let mut seen : NameSet := {}
    let mut todo : List Name := [n]
    while !todo.isEmpty do
      let c := todo.head!
      todo := todo.tail!
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | continue
      unless ci matches .defnInfo _ do continue
      let some v := ci.value? | continue
      unless (`LHL.Examples).isPrefixOf c || (`LHL.Bench).isPrefixOf c || (`LambdaHoare.Specs).isPrefixOf c || (`LambdaHoare.Certs).isPrefixOf c || (ArmCheck.moduleOf env c).isNone do
        continue
      unless out.contains c do out := out.push c
      for d in v.getUsedConstants do
        if pre.isPrefixOf d && !seen.contains d && !d.isInternal then todo := d :: todo
  return out

/-- One body to prove: its goal (with the locals defined), procedure and ELPI query. -/
structure Body where
  goal : MVarId
  proc : String
  query : String
  locals : Array Name
  src : String := ""

/-- Bind the parts of a body goal to locals and build its query.  `entry` and `post` are the
    body goal's entry state and postcondition; `rebuild s q` its type over the locals. -/
def prepareBody (m : Method) (cert : Cert) (g : MVarId) (proc : String) (entry post : Expr)
    (rebuild : Expr → Expr → MetaM Expr) : MetaM Body := do
  let stTy := mkConst ``LHL.State
  let exTy := mkConst ``LHL.Exit
  let (g, s0) ← defineLocal g `lh_s0 stTy entry
  let (g, q) ← defineLocal g `lh_Q (← mkArrow exTy (mkSort .zero)) post
  let mut gl := g
  let mut locals : Array Name := #[`lh_s0, `lh_Q]
  let mut invNames : Array String := #[]
  if let some pc := cert.find? proc then
    let invTy ← mkArrow stTy (← mkArrow stTy (mkSort .zero))
    let mut k := 0
    for inv in pc.invs do
      let n := Name.mkSimple s!"lh_inv_{idPart proc}_{k}"
      let (g', _) ← defineLocal gl n invTy inv
      gl := g'; locals := locals.push n; invNames := invNames.push n.toString
      k := k + 1
  let mut cinfos : Array String := #[]
  for pc in cert.procs do
    if pc.name == "main" then continue
    match pc.pre?, pc.post? with
    | some pre, some post =>
      let pn := Name.mkSimple s!"lh_pre_{idPart pc.name}"
      let qn := Name.mkSimple s!"lh_post_{idPart pc.name}"
      let (g1, _) ← defineLocal gl pn (← inferType pre) pre
      let (g2, _) ← defineLocal g1 qn (← inferType post) post
      gl := g2; locals := locals.push pn |>.push qn
      cinfos := cinfos.push s!"cinfo {strLit pc.name} {strLit pc.kind} {strLit pn.toString} {strLit qn.toString}"
    | _, _ =>
      cinfos := cinfos.push s!"cinfo {strLit pc.name} {strLit pc.kind} \"\" \"\""
  let ty ← gl.withContext do
    let lctx ← getLCtx
    let some s0d := lctx.findFromUserName? `lh_s0 | throwError "lh: lost lh_s0"
    let some qd := lctx.findFromUserName? `lh_Q | throwError "lh: lost lh_Q"
    rebuild s0d.toExpr qd.toExpr
  let g ← gl.replaceTargetDefEq ty
  let _ := s0
  let _ := q
  let invs := ", ".intercalate (invNames.toList.map strLit)
  let query := s!"{m.query} \{\{LambdaHoare.Proof.auxProg}} {strLit proc} \"lh_s0\" \"lh_Q\" " ++
    s!"[{invs}] [{", ".intercalate cinfos.toList}] Src N"
  return { goal := g, proc, query, locals }

/-- Run the ELPI queries of `bodies`, with the program bound to an auxiliary constant. -/
unsafe def runQueries (m : Method) (prog : Expr) (bodies : Array Body) : TacticM (Array Body) := do
  let aux := `LambdaHoare.Proof.auxProg
  withoutModifyingEnv do
    addDecl (Declaration.defnDecl
      (mkDefinitionValEx aux [] (mkConst ``LHL.Program) prog ReducibilityHints.abbrev
        DefinitionSafety.safe []))
    let mut out := #[]
    for b in bodies do
      let sols ← Elpi.query lh_proof b.query 1000000000000
      match sols.head? with
      | some (.ok sol) =>
        let some src := (sol.get? "Src" : Option String) | throwError "{m.tactic}: no term"
        out := out.push { b with src }
      | some (.error e) => throwError "{m.tactic}: {e}"
      | none => throwError "{m.tactic}: no clause applies to the body of {b.proc}"
    return out

/-- Split every hypothesis that is a conjunction or an existential, then substitute equations
    whose side is a variable: the obligations' hypotheses in the shape the tactics use. -/
partial def destructHyps (g : MVarId) : MetaM MVarId := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isLet then continue
    let t ← whnf (← instantiateMVars d.type)
    if t.isAppOfArity ``And 2 || t.isAppOfArity ``Exists 2 then
      let gs ← g.cases d.fvarId
      if h : gs.size = 1 then return ← destructHyps gs[0].mvarId
  return g

/-- The frame equations among the hypotheses: `τ.glob = e` and `τ.loc x = e` with `τ` a variable,
    by which the later state is rewritten to the earlier one. -/
def frameEqs (g : MVarId) : MetaM (Array FVarId) := g.withContext do
  let mut out := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail || d.isLet then continue
    let some (_, l, _) := (← instantiateMVars d.type).eq? | continue
    let isFrame := (l.isAppOfArity ``LHL.State.glob 1 && l.appArg!.isFVar) ||
      (l.isAppOfArity ``LHL.State.loc 2 && (l.getArg! 0).isFVar)
    if isFrame then out := out.push d.fvarId
  return out

elab "lh_destruct" : tactic => do
  let [g] ← getUnsolvedGoals | return
  setGoals [← destructHyps g]
  try evalTactic (← `(tactic| subst_vars)) catch _ => pure ()
  let [g] ← getUnsolvedGoals | return
  let mut g := g
  for h in ← frameEqs g do
    let r : Option MVarId ← g.withContext do
      unless (← getLCtx).contains h do return some g
      let thms ← ({} : SimpTheorems).add (.fvar h) #[] (mkFVar h)
      let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
      let others := (← getLCtx).foldl (init := #[]) fun acc d =>
        if d.isImplementationDetail || d.isLet || d.fvarId == h then acc else acc.push d.fvarId
      let others ← others.filterM fun f => do return (← inferType (← f.getType)).isProp
      try
        match (← simpGoal g ctx (fvarIdsToSimp := others)).1 with
        | none => return none
        | some (_, g') => return some g'
      catch _ => return some g
    match r with
    | none => setGoals []; return
    | some g' => g := g'
  setGoals [g]

/-- Close a residual goal with the method's list (each entry must close it), then the `using`
    tactic; `none` on success, else the goal as text. -/
def closeResidual (m : Method) (unfold : Array Name) (g : MVarId) (usingTac? : Option Syntax) :
    TacticM (Option String) := do
  let names := ", ".intercalate (unfold.toList.map toString)
  let pre := s!"(intros; (try simp only [{names}] at *); (try simp only [LHL.State.gv, LHL.State.arr, LHL.GlobalState.gv, LHL.GlobalState.arr, LHL.Exit.state, LHL.Exit.retVal, LHL.calleeEntry, LHL.assignParams, LHL.Contract.returning, LHL.Contract.void] at *); lh_destruct; (try {m.normalize}); all_goals intros; all_goals lh_destruct)"
  for tac in m.residual do
    if ← closes g s!"set_option linter.unusedSimpArgs false in ({pre} <;> {tac})" then return none
  if let some u := usingTac? then
    let s ← saveState
    try
      setGoals [g]
      runTac s!"set_option linter.unusedSimpArgs false in {pre}"
      if (← getUnsolvedGoals).isEmpty then return none
      evalTactic u
      if (← getUnsolvedGoals).isEmpty then return none
      s.restore
    catch _ => s.restore
  return some (toString (← ppGoal g))

/-- At `main`'s entry: `hlen_<a> : (σ₀.glob.arrs a).length = v.toNat` for each declared array whose
    size evaluates (by reduction) to `v` in `σ₀`, from `hentry : IsEntryState prog σ₀`. -/
def entryLengths (prog : Expr) (g : MVarId) : TacticM MVarId := g.withContext do
  let lctx ← getLCtx
  let some s0 := lctx.findFromUserName? `σ₀ | return g
  let mut g := g
  for a in ← Cert.listElems (mkApp (mkConst ``LHL.Program.arrays) prog) do
    let a ← whnf a
    let (``Prod.mk, #[_, _, ga, size]) := a.getAppFnArgs | continue
    let (``LHL.GAVar.mk, #[nm]) := (← whnf ga).getAppFnArgs | continue
    let name ← Cert.strOf nm
    let r ← whnf (mkApp2 (mkConst ``LHL.evalExpr) size s0.toExpr)
    let (``Except.ok, #[_, _, v]) := r.getAppFnArgs | continue
    let arr := mkApp2 (mkConst ``LHL.GlobalState.arrs) (mkApp (mkConst ``LHL.State.glob) s0.toExpr) ga
    let len := mkApp2 (mkConst ``List.length [0]) (mkConst ``Int) arr
    let ty ← mkEq len (mkApp (mkConst ``Int.toNat) v)
    let pf ← mkFreshExprSyntheticOpaqueMVar ty
    let saved ← getGoals
    setGoals [pf.mvarId!]
    runTac s!"(obtain ⟨gv, ct, hσ, hl⟩ := hentry; have h := hl ⟨{strLit name}⟩; subst hσ; exact h)"
    setGoals saved
    let g' ← g.assert (Name.mkSimple s!"hlen_{idPart name}") ty pf
    let (_, g'') ← g'.intro1P
    g := g''
  return g

/-- The tactic: split the statement per procedure, build each body's term in ELPI, close the
    residual goals. -/
unsafe def run (m : Method) (certId? : Option Syntax) (usingTac? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity m.stmt 2 do
    throwError "{m.tactic}: the goal is not {m.stmt} S P"
  let prog := tgt.appArg!
  let cert ← match certId? with
    | some id => do
      let n ← realizeGlobalConstNoOverloadWithInfo id
      Cert.read n m.tactic m.arm tgt
    | none => pure { name := "none" }
  let specs ← Cert.specsExpr cert "main"
  let specsStx ← Term.exprToSyntax specs
  let ofSpecs := mkIdent m.ofSpecs
  evalTactic (← `(tactic| refine $ofSpecs (specs := $specsStx) ?_ ?_))
  let [gProcs, gMain] ← getGoals | throwError "{m.tactic}: unexpected goals after splitting"
  let mut todo : Array (MVarId × String) := #[]
  setGoals [gProcs]
  runTac "intro p s hs"
  runTac "simp only [LHL.specOf] at hs"
  for pc in cert.procs do
    if pc.name == "main" then continue
    if (← getGoals).isEmpty then break
    runTac "split at hs"
    let gs ← getGoals
    let some gT := gs.head? | break
    setGoals [gT]
    runTac "rename_i hp; cases hs; subst hp; refine ⟨_, rfl, ?_⟩; rintro ⟨γ, vs⟩ hlen hpre"
    todo := todo.push (← getMainGoal, pc.name)
    setGoals gs.tail
  unless (← getGoals).isEmpty do
    runTac "first | cases hs | simp at hs"
  setGoals [gMain]
  runTac "refine ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩"
  let gm ← entryLengths prog (← getMainGoal)
  todo := todo.push (gm, "main")
  let mut prepared := #[]
  for (bg, p) in todo do
    let (entry, post, rebuild) ← bg.withContext do m.parts (← instantiateMVars (← bg.getType))
    let b ← bg.withContext do
      prepareBody m cert bg p entry post (fun s q => pure (rebuild s q))
    prepared := prepared.push b
  let bodies ← runQueries m prog prepared
  let unfold0 ← ownDefs tgt
  let mut residuals : Array (MVarId × Array Name) := #[]
  for b in bodies do
    if (← getBoolOption `lh.print_term) then logInfo m!"{m.tactic} term for {b.proc}:\n{b.src}"
    setGoals [b.goal]
    let stx ← parseTerm b.src
    let mvs ← withMainContext do
      let (e, mvs) ← elabTermWithHoles stx (← b.goal.getType) m.tactic.toName
      b.goal.assign e
      pure mvs
    for mv in mvs do residuals := residuals.push (mv, b.locals ++ unfold0)
  let mut failed : Array String := #[]
  for (r, unfold) in residuals do
    if let some goal ← closeResidual m unfold r usingTac? then failed := failed.push goal
  unless failed.isEmpty do
    throwError "{m.tactic}: failed\n  residual goals not closed by {" | ".intercalate m.residual}:\n{"\n---\n".intercalate failed.toList}\n  doc:   {m.doc}"
  setGoals []

end LambdaHoare.Proof
