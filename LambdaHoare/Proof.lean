import LambdaHoare.Cert
import LambdaHoare.Candidates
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
elpi_accumulate lh_proof file "../elpi/lh_eval.elpi"
elpi_accumulate lh_proof file "../elpi/lh_assn.elpi"
elpi_accumulate lh_proof file "../elpi/lh_cert.elpi"
elpi_accumulate lh_proof file "../elpi/lh_wp.elpi"
elpi_accumulate lh_proof file "../elpi/lh_hoare.elpi"
elpi_accumulate lh_proof file "../elpi/lh_vcgen.elpi"
elpi_accumulate lh_proof file "../elpi/lh_opsem.elpi"

register_option lh.print_term : Bool := {
  defValue := false
  descr := "print the proof term lh_wp / lh_hoare build in ELPI"
}

register_option lh.errors.json : Bool := {
  defValue := false
  descr := "print lh_wp / lh_hoare failures as one JSON object"
}

initialize registerTraceClass `lh.proof
/-- Measurements for `bench/` (times, sizes, heartbeats). -/
initialize registerTraceClass `lh.bench

def strLit (s : String) : String := (repr s).pretty

-- @tg: implements:: [[openspec:lh-proof-layer#Residual goals by method]]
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
  /-- The rule headers errors name: `whileDo`, `call`, `seq` (`<Ctor> — File.lean:L<n>`). -/
  rule : String → String
  /-- The contract-list lookup the split unfolds (`LHL.specOf`, or the opsem library's). -/
  specOf : Name := ``LHL.specOf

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
  /-- Obligations left to Lean, and the assertions inferred: per `seq`, conditional, leaf. -/
  obls : Nat := 0
  seqs : Nat := 0
  ites : Nat := 0
  leaves : Nat := 0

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
    s!"[{invs}] [{", ".intercalate cinfos.toList}] Src N NS NI NL"
  return { goal := g, proc, query, locals }

/-- The 1-based pre-order index of the first call of `callee` in `c`, LHL's `call<k>` marker. -/
def callIndex (c : LHL.Cmd) (callee : String) : Option Nat :=
  (go c 0).1
where
  go : LHL.Cmd → Nat → Option Nat × Nat
    | .call p _, k | .lcall _ p _, k => if p.name == callee then (some (k + 1), k + 1) else (none, k + 1)
    | .seq a b, k | .ite _ a b, k =>
      match go a k with
      | (some i, k) => (some i, k)
      | (none, k) => go b k
    | .whileDo _ a, k => go a k
    | _, k => (none, k)

/-- An ELPI failure (`lh.fail.json`, `elpi/lh_cert.elpi`) as the message the spec gives. -/
unsafe def elpiError (m : Method) (cert : String) (prog : Expr) (e : String) : MetaM String := do
  let .ok j := Json.parse e | return s!"{m.tactic}: {e}"
  let str (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
  let idx : Nat := (j.getObjValAs? Nat "index").toOption.getD 0
  let p := str "proc"
  match str "kind" with
  | "unused-invariant" =>
    return s!"{m.tactic}: {cert}.{p}.invs[{idx}] is unused: {p} has {idx} loop{if idx == 1 then "" else "s"} (docs/proof-layer.md#loop-invariants)"
  | "missing-invariant" =>
    return s!"{m.tactic}: no invariant for while{idx+1} of {p}: add one to {cert}.{p}.invs (docs/proof-layer.md#loop-invariants)"
  | "no-contract" =>
    let callee := str "rule"
    let pr ← evalExpr LHL.Program (mkConst ``LHL.Program) prog
    let at_ := match LHL.findProc pr.procs ⟨p⟩ |>.bind (callIndex ·.body callee) with
      | some k => s!" at call<{k}>" | none => ""
    return s!"{m.tactic}: no contract for procedure {callee}, called in {p}{at_}; add (⟨\"{callee}\"⟩, …) to {cert} (docs/proof-layer.md#contracts)"
  | "no-procedure" => return s!"{m.tactic}: the program has no procedure {p}"
  | _ => return s!"{m.tactic}: {e}"

/-- Run the ELPI queries of `bodies`, with the program bound to an auxiliary constant. -/
unsafe def runQueries (m : Method) (prog : Expr) (bodies : Array Body) (cert : String := "none") :
    TacticM (Array Body) := do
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
        let num (v : String) : Nat := ((sol.get? v : Option Int).getD 0).toNat
        out := out.push { b with src, obls := num "N", seqs := num "NS", ites := num "NI",
                                 leaves := num "NL" }
      | some (.error e) => throwError (← elpiError m cert prog s!"{e}")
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
    tactic; `.ok` with the tactic that closed it, else `.error` with the goal as text. -/
def closeResidual (m : Method) (unfold : Array Name) (g : MVarId) (usingTac? : Option Syntax) :
    TacticM (Except String String) := do
  let names := ", ".intercalate (unfold.toList.map toString)
  let pre := s!"(intros; (try simp only [{names}] at *); (try simp only [LHL.State.gv, LHL.State.arr, LHL.GlobalState.gv, LHL.GlobalState.arr, LHL.Exit.state, LHL.Exit.retVal, LHL.calleeEntry, LHL.assignParams, LHL.Contract.returning, LHL.Contract.void] at *); lh_destruct; (try {m.normalize}); all_goals intros; all_goals lh_destruct)"
  for tac in m.residual do
    if ← closes g s!"set_option linter.unusedSimpArgs false in ({pre} <;> {tac})" then return .ok tac
  if let some u := usingTac? then
    let s ← saveState
    try
      setGoals [g]
      runTac s!"set_option linter.unusedSimpArgs false in {pre}"
      if (← getUnsolvedGoals).isEmpty then return .ok "normalization"
      evalTactic u
      if (← getUnsolvedGoals).isEmpty then return .ok "using"
      s.restore
    catch _ => s.restore
  return .error (toString (← ppGoal g))

/-- A failed residual goal, located: rule and premise, position, certificate entry, doc. -/
structure Failure where
  rule : String
  premise : String
  position : String
  entry : String
  goal : String
  doc : String
  deriving Inhabited

/-- The head of a goal's first conjunct, when it is a local such as `lh_inv_main_0`. -/
def headLocal (t : Expr) : MetaM (Option String) := do
  let t ← instantiateMVars t
  let t := if t.isAppOfArity ``And 2 then t.appFn!.appArg! else t
  let f := t.getAppFn
  if f.isFVar then return some (← f.fvarId!.getUserName).toString
  return none

/-- Locate a failed residual goal of the body of `proc`: by its name (`lhR_<proc>_while<k>_<premise>_<n>`,
    given by the loop clauses) or by the local its statement is about. -/
def locate (m : Method) (cert : String) (proc : String) (g : MVarId) (goal : String) :
    MetaM Failure := do
  let tag := (← g.getTag).toString
  let parts := tag.splitOn "_"
  if parts.head? == some "lhR" && parts.length ≥ 5 then
    let prem := parts[parts.length - 2]!
    let w := parts[parts.length - 3]!
    let k := ((w.drop 5).toString.toNat?.getD 1) - 1
    return { rule := m.rule "whileDo", premise := prem, position := s!"{proc}/{w}",
             entry := s!"{cert}.{proc}.invs[{k}]", goal, doc := "docs/proof-layer.md#loop-invariants" }
  match ← g.withContext do headLocal (← g.getType) with
  | some h =>
    if h.startsWith s!"lh_inv_{idPart proc}_" then
      let k := ((h.drop (s!"lh_inv_{idPart proc}_").length).toString.toNat?.getD 0)
      return { rule := m.rule "whileDo", premise := "entry", position := s!"{proc}/while{k+1}",
               entry := s!"{cert}.{proc}.invs[{k}]", goal, doc := "docs/proof-layer.md#loop-invariants" }
    if h.startsWith "lh_pre_" then
      let callee := (h.drop 7).toString
      return { rule := m.rule "call", premise := s!"pre of {callee}", position := s!"{proc}/call",
               entry := s!"{cert}.{callee}.spec", goal, doc := "docs/proof-layer.md#contracts" }
    if h == "lh_Q" then
      let entry := if proc == "main" then "none (the goal's spec)" else s!"{cert}.{proc}.spec"
      return { rule := m.rule "exit", premise := "postcondition", position := proc, entry, goal,
               doc := "docs/proof-layer.md#contracts" }
    pure ()
  | none => pure ()
  return { rule := m.rule "leaf", premise := "evaluation fact", position := proc, entry := "none",
           goal, doc := "docs/proof-layer.md#residual-goals" }

/-- The structured error (D-M3-5): text, or one JSON object with `lh.errors.json`. -/
def failureMessage (m : Method) (usingTac? : Option Syntax) (fs : Array Failure) : CoreM String := do
  let tried := " | ".intercalate m.residual ++ (if usingTac?.isSome then " | using …" else "")
  if (← getBoolOption `lh.errors.json) then
    let f := fs[0]!
    let j := Json.mkObj [("tactic", m.tactic), ("rule", f.rule), ("premise", f.premise),
      ("position", f.position), ("entry", f.entry), ("goal", f.goal), ("tried", tried),
      ("doc", f.doc), ("more", toJson (fs.size - 1))]
    return s!"{m.tactic}: {j.compress}"
  let one (f : Failure) : String :=
    s!"  rule:     {f.rule}, premise {f.premise}\n  position: {f.position}\n  entry:    {f.entry}\n" ++
    s!"  goal:\n{f.goal}\n  tried:    {tried}\n  doc:      {f.doc}"
  return s!"{m.tactic}: failed\n" ++ "\n---\n".intercalate (fs.toList.map one)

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

/-- The tactic on one certificate: split the statement per procedure, build each body's term in
    ELPI, close the residual goals. -/
unsafe def runWith (m : Method) (cert : Cert) (usingTac? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let prog := tgt.appArg!
  let specs ← Cert.specsExpr cert "main"
  let specsStx ← Term.exprToSyntax specs
  let ofSpecs := mkIdent m.ofSpecs
  evalTactic (← `(tactic| refine $ofSpecs (specs := $specsStx) ?_ ?_))
  let [gProcs, gMain] ← getGoals | throwError "{m.tactic}: unexpected goals after splitting"
  let mut todo : Array (MVarId × String) := #[]
  setGoals [gProcs]
  runTac "intro p s hs"
  runTac s!"simp only [{m.specOf}] at hs"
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
  let bodies ← runQueries m prog prepared cert.name
  let unfold0 ← ownDefs tgt
  let mut residuals : Array (MVarId × Array Name × String) := #[]
  if cert.find? "main" |>.isSome then
    trace[lh.proof] "main.spec ignored: the goal's spec is used"
  for b in bodies do
    trace[lh.proof] "{b.proc}: inferred {b.seqs} {m.rule "seq"} assertions, {b.ites} conditional and {b.leaves} leaf preconditions; {b.obls} obligations left to Lean"
    if (← getBoolOption `lh.print_term) then logInfo m!"{m.tactic} term for {b.proc}:\n{b.src}"
    setGoals [b.goal]
    let stx ← parseTerm b.src
    let mvs ← withMainContext do
      let (e, mvs) ← elabTermWithHoles stx (← b.goal.getType) m.tactic.toName
      b.goal.assign e
      pure mvs
    for mv in mvs do residuals := residuals.push (mv, b.locals ++ unfold0, b.proc)
  -- what the residual goals still say about programs, before any residual tactic runs
  let mut progConsts : NameSet := {}
  for (r, _, _) in residuals do
    for c in (← instantiateMVars (← r.getType)).getUsedConstants do
      if (`LHL.WP.WpD).isPrefixOf c || (`LHL.Hoare.HoareP).isPrefixOf c ||
          (`LambdaHoare.Opsem.SafeD).isPrefixOf c || (`LHL.Cmd).isPrefixOf c ||
          c == ``LHL.evalBExpr then
        progConsts := progConsts.insert c
  let shown := if progConsts.isEmpty then "none" else
    ", ".intercalate (progConsts.toList.map toString |>.mergeSort)
  trace[lh.proof] "residual goals mention WpD, HoareP, Cmd or evalBExpr: {shown}"
  let mut failed : Array Failure := #[]
  let mut closedBy : Std.HashMap String Nat := {}
  for (r, unfold, proc) in residuals do
    match ← closeResidual m unfold r usingTac? with
    | .ok tac => closedBy := closedBy.insert tac (closedBy.getD tac 0 + 1)
    | .error goal => failed := failed.push (← locate m cert.name proc r goal)
  let by_ := (m.residual ++ ["normalization", "using"]).filterMap fun t =>
    (closedBy.get? t).map fun n => s!"{t} {n}"
  trace[lh.proof] "{residuals.size} residual goals, {failed.size} not closed; closed by: {", ".intercalate by_}"
  unless failed.isEmpty do
    throwError (← failureMessage m usingTac? failed)
  setGoals []

register_option lh.maxCandidates : Nat := {
  defValue := 64
  descr := "the most candidate combinations lh_wp / lh_hoare try in Lean"
}

/-- The tactic: with `cert:=`, one certificate; with `candidates:=`, the combinations of a
    candidate list in order, filtered by shape and execution, until one proves the goal. -/
unsafe def run (m : Method) (certId? : Option Syntax) (usingTac? : Option Syntax)
    (candsId? : Option Syntax := none) : TacticM Unit := do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity m.stmt 2 do
    throwError "{m.tactic}: the goal is not {m.stmt} S P"
  match candsId? with
  | none =>
    let cert ← match certId? with
      | some id => do
        let n ← realizeGlobalConstNoOverloadWithInfo id
        Cert.read n m.tactic m.arm tgt id.getId
      | none => pure { name := "none" }
    runWith m cert usingTac?
  | some id =>
    let c ← realizeGlobalConstNoOverloadWithInfo id
    let max := lh.maxCandidates.get (← getOptions)
    let combos ← Candidates.combos c max
    let progE := tgt.appArg!
    let specE := tgt.appFn!.appArg!
    let prog ← evalExpr LHL.Program (mkConst ``LHL.Program) progE
    let pre ← Candidates.compilePre (mkApp (mkConst ``LHL.Spec.pre) specE) (← ownDefs tgt)
    let heads := Candidates.runHeads prog (pre.getD fun _ => true)
    let domain := "global scalars in {-2, …, 3}, arrays of their declared size (at most 3) with entries in {-2, …, 2}, " ++
      s!"{heads.size} entry states admitted by the precondition{if pre.isNone then " (precondition not decidable: all states)" else ""}, fuel 64"
    let mut tried : Array String := #[]
    for co in combos do
      let cert ← Cert.readExpr co.annots co.label m.tactic m.arm tgt
      if let some why ← Candidates.reject prog progE cert heads then
        tried := tried.push s!"{co.label}: rejected before Lean: {why}"
        trace[lh.proof] "{co.label}: rejected before Lean: {why}"
        continue
      let s ← saveState
      try
        runWith m cert usingTac?
        let chosen := ", ".intercalate (co.choice.toList.map fun (p, i, n) => s!"{p}: candidate {i+1} of {n}")
        logInfo m!"{m.tactic}: {chosen}"
        return
      catch e =>
        let msg := (← e.toMessageData.toString)
        let first := (msg.splitOn "\n").take 4 |> "\n    ".intercalate
        tried := tried.push s!"{co.label}: {first}"
        s.restore
    let msg : String := s!"{m.tactic}: no candidate combination of {c} proves the goal\n  tried:\n    " ++
      "\n    ".intercalate tried.toList ++
      s!"\n  execution filter: {domain}\n  This shows nothing about the program: it was not shown incorrect, and no proof was found. (docs/proof-layer.md#candidates)"
    throwError msg

end LambdaHoare.Proof
