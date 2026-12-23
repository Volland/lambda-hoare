import LambdaHoare.Cert
import LambdaHoare.Candidates
import LambdaHoare.Exec
import LambdaHoare.Region.Tactics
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

register_option lh.export : Bool := {
  defValue := false
  descr := "record the tactic script lh_wp / lh_hoare / lh_vcgen run, as Lean source, for lh_export"
}

register_option lh.export.id : Nat := {
  defValue := 0
  descr := "internal: the lh_export run a recorded script belongs to"
}

/-- The scripts recorded when `lh.export` is set (`LambdaHoare/Export.lean` assembles the task
    region from them), as source lines, and the constants the printed expressions use, per
    `lh_export` run: Lean elaborates theorem bodies in parallel, so one shared record would mix
    two exports' scripts. -/
initialize exportStore : IO.Ref (Std.HashMap Nat (Array String × NameSet)) ← IO.mkRef {}

def exportId : CoreM Nat := return lh.export.id.get (← getOptions)
def scriptSet (out : Array String) : CoreM Unit := do
  let i ← exportId
  exportStore.modify fun m => m.insert i (out, (m.getD i (#[], {})).2)
def scriptGet : CoreM (Array String) := do
  return ((← exportStore.get).getD (← exportId) (#[], {})).1
def constsModify (f : NameSet → NameSet) : CoreM Unit := do
  let i ← exportId
  exportStore.modify fun m => let (s, c) := m.getD i (#[], {}); m.insert i (s, f c)
def constsGet : CoreM NameSet := do
  return ((← exportStore.get).getD (← exportId) (#[], {})).2

def recording : CoreM Bool := return lh.export.get (← getOptions)

/-- Lean source for `e` that parses back to it: full names, binder types, typed numerals, no field
    notation, no elision (`bench/` round-trips every exported region).  The constants are
    recorded for the export's closure check. -/
def exprSrc (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  constsModify fun s => e.getUsedConstants.foldl (·.insert ·) s
  let opts := (← getOptions)
    |>.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true
    |>.setBool `pp.numericTypes true |>.setBool `pp.fieldNotation false
    |>.setBool `pp.structureInstances false |>.setBool `pp.proofs true
    |>.setBool `pp.coercions false |>.setBool `pp.deepTerms true |>.setBool `pp.mvars false
    |>.setBool `pp.letVarTypes true |>.set `pp.maxSteps (100000000 : Nat)
    |>.set `format.width (100000 : Nat)
  withOptions (fun _ => opts) do
    return toString (← ppExpr e)

/-- Indent every line of `s` after the first by `n` more spaces. -/
def indentRest (n : Nat) (s : String) : String :=
  ("\n" ++ String.ofList (List.replicate n ' ')).intercalate (s.splitOn "\n")

/-- A tactic line at `indent`, continuation lines kept under it. -/
def line (indent : Nat) (s : String) : String :=
  String.ofList (List.replicate indent ' ') ++ indentRest (indent + 4) s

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
  /-- With `lh.export`: the `let` and `change` lines that prepare the goal, as source. -/
  prep : Array String := #[]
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
  let rec_ ← recording
  let mut prep : Array String := #[]
  let letLine (g : MVarId) (n : Name) (ty v : Expr) : MetaM String := g.withContext do
    return s!"let {n} : {← exprSrc ty} := {← exprSrc v}"
  if rec_ then prep := prep.push (← letLine g `lh_s0 stTy entry)
  let (g, s0) ← defineLocal g `lh_s0 stTy entry
  let qTy ← mkArrow exTy (mkSort .zero)
  if rec_ then prep := prep.push (← letLine g `lh_Q qTy post)
  let (g, q) ← defineLocal g `lh_Q qTy post
  let mut gl := g
  let mut locals : Array Name := #[`lh_s0, `lh_Q]
  let mut invNames : Array String := #[]
  if let some pc := cert.find? proc then
    let invTy ← mkArrow stTy (← mkArrow stTy (mkSort .zero))
    let mut k := 0
    for inv in pc.invs do
      let n := Name.mkSimple s!"lh_inv_{idPart proc}_{k}"
      if rec_ then prep := prep.push (← letLine gl n invTy inv)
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
      if rec_ then prep := prep.push (← letLine gl pn (← inferType pre) pre)
      let (g1, _) ← defineLocal gl pn (← inferType pre) pre
      if rec_ then prep := prep.push (← letLine g1 qn (← inferType post) post)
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
  if rec_ then prep := prep.push (← gl.withContext do return s!"change {← exprSrc ty}")
  let g ← gl.replaceTargetDefEq ty
  let _ := s0
  let _ := q
  let invs := ", ".intercalate (invNames.toList.map strLit)
  let query := s!"{m.query} \{\{LambdaHoare.Proof.auxProg}} {strLit proc} \"lh_s0\" \"lh_Q\" " ++
    s!"[{invs}] [{", ".intercalate cinfos.toList}] Src N NS NI NL"
  return { goal := g, proc, query, locals, prep }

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

/-- Close a residual goal with the method's list (each entry must close it), then the `using`
    tactic; `.ok` with the tactic that closed it, else `.error` with the goal as text. -/
def residualPre (m : Method) (unfold : Array Name) : String :=
  let names := ", ".intercalate (unfold.toList.map toString)
  s!"(intros; (try simp only [{names}] at *); (try simp only [LHL.State.gv, LHL.State.arr, LHL.GlobalState.gv, LHL.GlobalState.arr, LHL.Exit.state, LHL.Exit.retVal, LHL.calleeEntry, LHL.assignParams, LHL.Contract.returning, LHL.Contract.void] at *); lh_destruct; (try {m.normalize}); all_goals intros; all_goals lh_destruct)"

/-- A `using` tactic as it appears in an exported script: the region defines `lh_using` from the
    tactic's own source (`LambdaHoare/Export.lean`), so its layout is kept. -/
def usingSrc (_u : Syntax) : CoreM String := return "lh_using"

/-- The residual closing `closeResidual` runs, as one tactic for every residual goal of a body:
    the first alternative that closes the goal. -/
def residualScript (m : Method) (unfold : Array Name) (usingTac? : Option Syntax) : CoreM String := do
  let pre := residualPre m unfold
  let alts := m.residual.map fun tac => s!"(({pre} <;> {tac}); done)"
  let alts ← match usingTac? with
    | some u => pure (alts ++ [s!"({pre}; done)", s!"({pre}; ({← usingSrc u}); done)"])
    | none => pure alts
  return s!"set_option linter.unusedSimpArgs false in all_goals first {String.join (alts.map (" | " ++ ·))}"

def closeResidual (m : Method) (unfold : Array Name) (g : MVarId) (usingTac? : Option Syntax) :
    TacticM (Except String String) := do
  let pre := residualPre m unfold
  for tac in m.residual do
    if ← closes g s!"set_option linter.unusedSimpArgs false in ({pre} <;> {tac})" then return .ok tac
  if let some u := usingTac? then
    let s ← saveState
    let mut normalized := ""
    try
      setGoals [g]
      runTac s!"set_option linter.unusedSimpArgs false in {pre}"
      if (← getUnsolvedGoals).isEmpty then return .ok "normalization"
      normalized := "\n".intercalate ((← (← getUnsolvedGoals).mapM fun g => do return toString (← ppGoal g)))
      evalTactic u
      if (← getUnsolvedGoals).isEmpty then return .ok "using"
      trace[lh.proof] "using left {(← getUnsolvedGoals).length} goals"
      s.restore
    catch e =>
      let msg ← match e with
        | .internal id _ => pure s!"internal exception {← id.getName}"
        | _ => e.toMessageData.toString
      s.restore
      trace[lh.proof] "using failed: {msg.take 3000}\n  on the goal after normalization:\n{normalized}"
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
def entryLengths (prog : Expr) (g : MVarId) : TacticM (MVarId × Array String) := g.withContext do
  let lctx ← getLCtx
  let some s0 := lctx.findFromUserName? `σ₀ | return (g, #[])
  let mut g := g
  let mut lines : Array String := #[]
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
    let tac := s!"(obtain ⟨gv, ct, hσ, hl⟩ := hentry; have h := hl ⟨{strLit name}⟩; subst hσ; exact h)"
    runTac tac
    setGoals saved
    if ← recording then
      lines := lines.push s!"have hlen_{idPart name} : {← exprSrc ty} := by {tac}"
    let g' ← g.assert (Name.mkSimple s!"hlen_{idPart name}") ty pf
    let (_, g'') ← g'.intro1P
    g := g''
  return (g, lines)

/-- The tactic on one certificate: split the statement per procedure, build each body's term in
    ELPI, close the residual goals. -/
unsafe def runWith (m : Method) (cert : Cert) (usingTac? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  let prog := tgt.appArg!
  let specs ← Cert.specsExpr cert "main"
  let specsStx ← Term.exprToSyntax specs
  let ofSpecs := mkIdent m.ofSpecs
  let rec_ ← recording
  let headSrc ← if rec_ then pure s!"refine {m.ofSpecs} (specs := {← exprSrc specs}) ?_ ?_" else pure ""
  evalTactic (← `(tactic| refine $ofSpecs (specs := $specsStx) ?_ ?_))
  let [gProcs, gMain] ← getGoals | throwError "{m.tactic}: unexpected goals after splitting"
  let mut todo : Array (MVarId × String) := #[]
  setGoals [gProcs]
  runTac "intro p s hs"
  runTac s!"simp only [{m.specOf}] at hs"
  let procIntro := "rename_i hp; cases hs; subst hp; refine ⟨_, rfl, ?_⟩; rintro ⟨γ, vs⟩ hlen hpre"
  for pc in cert.procs do
    if pc.name == "main" then continue
    if (← getGoals).isEmpty then break
    runTac "split at hs"
    let gs ← getGoals
    let some gT := gs.head? | break
    setGoals [gT]
    runTac procIntro
    todo := todo.push (← getMainGoal, pc.name)
    setGoals gs.tail
  let tailClose := !(← getGoals).isEmpty
  if tailClose then
    runTac "first | cases hs | simp at hs"
  setGoals [gMain]
  let mainIntro := "refine ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩"
  runTac mainIntro
  let (gm, haves) ← entryLengths prog (← getMainGoal)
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
      if rec_ then
        let e' ← instantiateMVars e
        constsModify fun s => e'.getUsedConstants.foldl (·.insert ·) s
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
  if rec_ then
    -- the script this run executed, body by body, in the goals' order
    let block (b : Body) (ind : Nat) : CoreM (Array String) := do
      let close ← residualScript m (b.locals ++ unfold0) usingTac?
      return (b.prep.map (line ind ·)) ++ #[line ind s!"refine {b.src}", line ind close]
    let mut out : Array String := #[line 0 headSrc, line 0 "· intro p s hs", line 2 s!"simp only [{m.specOf}] at hs"]
    for b in bodies do
      if b.proc == "main" then continue
      out := out ++ #[line 2 "split at hs", line 2 s!"· {procIntro}"] ++ (← block b 4)
    if tailClose then out := out.push (line 2 "first | cases hs | simp at hs")
    out := out.push (line 0 s!"· {mainIntro}")
    out := out ++ haves.map (line 2 ·)
    for b in bodies do
      if b.proc == "main" then out := out ++ (← block b 2)
    scriptSet out
    let mut cs : NameSet := ← constsGet
    for n in unfold0 do cs := cs.insert n
    for b in bodies do
      for c in (← instantiateMVars (mkMVar b.goal)).getUsedConstants do cs := cs.insert c
    constsModify fun _ => cs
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
