import LambdaHoare.Proof
import LHL.Vcgen.VcgenHelpers

/-!
# `lh_vcgen`: proofs of `LHL.Vcgen.ProgramProvable`

`theorem x_ok : LHL.Vcgen.ProgramProvable S P := by lh_vcgen cert:=x.cert` closes the goal with
`LHL.Vcgen.ProgramProvable.intro A invs [] procs main` (`LHL/Vcgen/Vcgen.lean:610`): `A` is the
certificate without `main`'s entry, `invs` are `main`'s invariants, and there is no cut.  For each
body, ELPI (`elpi/lh_vcgen.elpi`) annotates the body (`annotAux`), computes its conditions
(`vcj`, `rel`) with LHL's markers, and a proof skeleton; the Lean side checks the conditions
against LHL's `vcj` by definitional equality before elaborating the skeleton, whose leaves are
residual goals tagged `<proc>.<kind><k>.<label>`.  Each residual goal is reverted and handed to
LHL's own tactics: `vc_gen`, `vc_intros`, then `first | vc_arith | omega | simp_all`, then the
`using` tactic if one is given.
-/

namespace LambdaHoare.Vcgen

open Lean Meta Elab Tactic LambdaHoare.Proof LambdaHoare.Cert

/-- `OkThen r k` from `r = .ok v` and `k v`. -/
theorem okThen_of {α : Type} {r : Except LHL.Fault α} {k : α → Prop} {v : α} (h : r = .ok v)
    (p : k v) : LHL.Vcgen.OkThen r k := by
  subst h; exact p

/-- An evaluation fact as `OkThen`, the form LHL's `vc_gen` rewrites. -/
theorem eq_ok_of_okThen {α : Type} {r : Except LHL.Fault α} {v : α}
    (h : LHL.Vcgen.OkThen r fun w => w = v) : r = .ok v := by
  cases r with
  | ok w => exact congrArg Except.ok h
  | error _ => exact h.elim

/-- `retThen e k` through a `returning` contract's postcondition: `e` returned some `v` (else
    the postcondition is `False`), and `k v`. -/
theorem retThen_returning {pre : LHL.InitialState → Prop}
    {post : LHL.InitialState → Int → LHL.GlobalState → Prop} {i : LHL.InitialState}
    {e : LHL.Exit} {k : Int → Prop} (h : (LHL.Contract.returning pre post).post i e)
    (hk : ∀ v (σ : LHL.State), e = .ret (some v) σ → post i v σ.glob → k v) :
    LHL.Vcgen.retThen e k := by
  cases e with
  | ok σ => exact h.elim
  | ret mv σ =>
    cases mv with
    | none => exact h.elim
    | some v => exact hk v σ rfl h

register_option lh.discharge : Bool := {
  defValue := true
  descr := "lh_vcgen closes its residual goals (false: leave them, tagged by LHL's markers)"
}

register_option lh.vcgen.inject : String := {
  defValue := ""
  descr := "tests only: a fault injected into the ELPI conditions (`drop-wframe`), to check that \
    LHL's vcj wins on disagreement"
}

/-- The `vcj` equation a marker kind belongs to, for errors. -/
def vcjRule : String → String
  | "assign" => "vcj.lassign — Vcgen/Vcgen.lean:L519"
  | "store" => "vcj.store — Vcgen/Vcgen.lean:L523"
  | "assert" => "vcj.assert — Vcgen/Vcgen.lean:L529"
  | "assume" => "vcj.assume — Vcgen/Vcgen.lean:L531"
  | "ret" => "vcj.ret — Vcgen/Vcgen.lean:L534"
  | "call" => "vcj.call — Vcgen/Vcgen.lean:L536"
  | "if" => "vcj.ite_none — Vcgen/Vcgen.lean:L546"
  | "while" => "vcj.whileDo — Vcgen/Vcgen.lean:L568"
  | _ => "vcj — Vcgen/Vcgen.lean:L516"

/-- The marker kind of a tag's last `<kind><k>` part, and `k`. -/
def lastMarker (tag : String) : Option (String × Nat) := Id.run do
  let mut out := none
  for p in tag.splitOn "." do
    let kind := String.ofList (p.toList.takeWhile Char.isAlpha)
    let num := String.ofList (p.toList.dropWhile Char.isAlpha)
    if !kind.isEmpty && !num.isEmpty && num.all Char.isDigit then
      out := some (kind, num.toNat!)
  return out

/-- A failed leaf, located by its tag. -/
def locateVc (cert : String) (proc : String) (tag : String) (goal : String) : Failure :=
  let label := (tag.splitOn ".").getLast!
  match lastMarker tag with
  | some ("while", k) =>
    { rule := vcjRule "while", premise := label, position := tag,
      entry := s!"{cert}.{proc}.invs[{k - 1}]", goal, doc := "docs/vcgen.md#loops" }
  | some ("call", _) =>
    { rule := vcjRule "call", premise := label, position := tag,
      entry := s!"{cert} (the callee's spec)", goal, doc := "docs/vcgen.md#calls" }
  | some (kind, _) =>
    { rule := vcjRule kind, premise := label, position := tag,
      entry := if label == "post" then s!"{cert}.{proc}.spec" else "none", goal,
      doc := "docs/vcgen.md#residual-goals" }
  | none =>
    { rule := "vcj — Vcgen/Vcgen.lean:L516", premise := label, position := tag,
      entry := if proc == "main" then "none (the goal's spec)" else s!"{cert}.{proc}.spec", goal,
      doc := "docs/vcgen.md#residual-goals" }

/-- The method record the shared error format needs. -/
def vcgenMethod : Method where
  tactic := "lh_vcgen"
  arm := "vcgen"
  residual := ["vc_arith", "omega", "simp_all"]
  normalize := "vc_gen"
  query := "lh.vc.q"
  doc := "docs/vcgen.md"
  stmt := ``LHL.Vcgen.ProgramProvable
  ofSpecs := ``LHL.Vcgen.ProgramProvable.intro
  parts := fun _ => throwError "lh_vcgen: no parts"
  rule := vcjRule

/-- Revert every hypothesis, for LHL's `vc_gen`/`vc_intros`. -/
elab "lh_revert_all" : tactic => do
  let g ← getMainGoal
  let fvs ← g.withContext do
    return (← getLCtx).foldl (init := #[]) fun acc d =>
      if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g) ← g.revert fvs (preserveOrder := true)
  replaceMainGoal [g]

/-- The `Annots` the certificate gives `A` (every entry but `main`'s), and `main`'s invariants. -/
def annotsOf (cert : Cert) : MetaM (Expr × Expr) := do
  let invTy := mkConst ``LHL.Vcgen.Inv
  let annTy := mkConst ``LHL.Vcgen.ProcAnn
  let pnTy := mkConst ``LHL.PName
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) pnTy annTy
  let optInv := mkApp (mkConst ``Option [0]) invTy
  let mut l := mkApp (mkConst ``List.nil [0]) pairTy
  let mut mainInvs := mkApp (mkConst ``List.nil [0]) invTy
  for p in cert.procs.reverse do
    let invs ← p.invs.foldrM (init := mkApp (mkConst ``List.nil [0]) invTy) fun i acc =>
      pure (mkApp3 (mkConst ``List.cons [0]) invTy i acc)
    if p.name == "main" then
      mainInvs := invs
      continue
    let ann := mkApp4 (mkConst ``LHL.Vcgen.ProcAnn.mk) p.spec invs
      (mkApp (mkConst ``List.nil [0]) optInv) (mkConst ``Bool.true)
    let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) pnTy annTy
      (mkApp (mkConst ``LHL.PName.mk) (mkStrLit p.name)) ann
    l := mkApp3 (mkConst ``List.cons [0]) pairTy pair l
  return (l, mainInvs)

/-- One body: the goal (`InProc n (vcj …)` or `vcj …`), its procedure, its locals and holes. -/
structure VcBody where
  goal : MVarId
  proc : String
  locals : Array Name := #[]
  vcSrc : String := ""
  pfSrc : String := ""
  tags : Std.HashMap String String := {}
  leaves : Nat := 0

/-- Bind the parts of a `vcj` goal to locals (`lh_F`, `lh_G`, `lh_U`, `lh_V`, `lh_s0`, `lh_Q`, the
    invariants and the contracts) and build its query. -/
def prepareVc (cert : Cert) (g : MVarId) (proc : String) : MetaM (VcBody × String) := do
  let t ← instantiateMVars (← g.getType)
  let inner := if t.isAppOfArity ``LHL.Vcgen.InProc 2 then t.appArg! else t
  unless inner.isAppOfArity ``LHL.Vcgen.vcj 10 do
    throwError "lh_vcgen: expected the conditions `vcj …` of {proc}, got {inner}"
  let a := inner.getAppArgs
  let mut gl := g
  let mut locals : Array Name := #[]
  for (n, i) in [(`lh_F, 0), (`lh_G, 1), (`lh_U, 2), (`lh_V, 3), (`lh_s0, 4), (`lh_Q, 5)] do
    let v := a[i]!
    let (g', _) ← gl.withContext do defineLocal gl n (← inferType v) v
    gl := g'; locals := locals.push n
  let mut invNames : Array String := #[]
  if let some pc := cert.find? proc then
    let invTy := mkConst ``LHL.Vcgen.Inv
    let mut k := 0
    for inv in pc.invs do
      let n := Name.mkSimple s!"lh_inv_{idPart proc}_{k}"
      let (g', _) ← gl.withContext do defineLocal gl n invTy inv
      gl := g'; locals := locals.push n; invNames := invNames.push n.toString
      k := k + 1
  let mut cinfos : Array String := #[]
  for pc in cert.procs do
    if pc.name == "main" then continue
    match pc.pre?, pc.post? with
    | some pre, some post =>
      let pn := Name.mkSimple s!"lh_pre_{idPart pc.name}"
      let qn := Name.mkSimple s!"lh_post_{idPart pc.name}"
      let (g1, _) ← gl.withContext do defineLocal gl pn (← inferType pre) pre
      let (g2, _) ← g1.withContext do defineLocal g1 qn (← inferType post) post
      gl := g2; locals := locals.push pn |>.push qn
      cinfos := cinfos.push s!"cinfo {strLit pc.name} {strLit pc.kind} {strLit pn.toString} {strLit qn.toString}"
    | _, _ => cinfos := cinfos.push s!"cinfo {strLit pc.name} {strLit pc.kind} \"\" \"\""
  let invs := ", ".intercalate (invNames.toList.map strLit)
  let query := s!"lh.vc.q \{\{LambdaHoare.Proof.auxProg}} {strLit proc} [{invs}] " ++
    s!"[{", ".intercalate cinfos.toList}] \"lh_Q\" {strLit (lh.vcgen.inject.get (← getOptions))} Vc Pf Tags NL"
  return ({ goal := gl, proc, locals }, query)

/-- The heads `mismatchAt` stops reducing at: LHL's markers and the connectives. -/
def stopHeads : List Name :=
  [``LHL.Vcgen.At, ``LHL.Vcgen.Lbl, ``LHL.Vcgen.Rest, ``LHL.Vcgen.Hyp, ``LHL.Vcgen.Join,
   ``LHL.Vcgen.InProc, ``LHL.Vcgen.OkThen, ``LHL.Vcgen.retThen, ``LHL.Vcgen.callPost,
   ``LHL.Vcgen.Frame, ``And, ``Or, ``Eq, ``Exists, ``True, ``False]

/-- Unfold the generator (`vcj`, `rel`, `callVC`, …) at the head of `e`, up to a marker. -/
def headReduce (e : Expr) : MetaM Expr :=
  whnfHeadPred e fun e => pure <| match e.getAppFn.constName? with
    | some n => !stopHeads.contains n
    | none => false

/-- The path element of a marker application: `while1` for `At`, `inductive` for `Lbl`, `wframe`
    for `Hyp`, as LHL's tags read; `none` for anything else. -/
def markerStep (e : Expr) : MetaM (Option String) := do
  let some f := e.getAppFn.constName? | return none
  let args := e.getAppArgs
  let kind := match args[0]? with
    | some (Expr.lit (Literal.strVal x)) => x
    | _ => "?"
  if f == ``LHL.Vcgen.At && args.size == 3 then
    let n ← evalNat (← instantiateMVars args[1]!)
    return some (kind ++ (n.map toString).getD "")
  if (f == ``LHL.Vcgen.Lbl && args.size == 2) || (f == ``LHL.Vcgen.Hyp && args.size == 3) then
    return some kind
  return none

/-- The first marker path at which two condition terms differ: both are walked through LHL's
    markers, the connectives and the binders, unfolding the generator on the reference side
    (`b`). `Rest` starts the path again, as the goals' tags do; at the difference, the marker the
    reference expects there (a hypothesis it binds, a label) ends the path. -/
partial def mismatchAt (path : List String) (a b : Expr) : MetaM (List String) := do
  if ← withNewMCtxDepth (isDefEq a b) then return []
  let a ← whnfCore a
  let b ← headReduce (← whnfCore b)
  let expected : MetaM (List String) := do
    let e := match b with
      | .forallE _ d _ _ => d
      | _ => b
    match ← markerStep e with
    | some s => return (s :: path).reverse
    | none => return path.reverse
  match a, b with
  | .forallE n d₁ b₁ _, .forallE _ d₂ b₂ _ =>
    unless ← withNewMCtxDepth (isDefEq d₁ d₂) do
      return ← mismatchAt path d₁ d₂
    return ← withLocalDeclD n d₁ fun x => mismatchAt path (b₁.instantiate1 x) (b₂.instantiate1 x)
  | .lam n d₁ b₁ _, .lam _ _ b₂ _ =>
    return ← withLocalDeclD n d₁ fun x => mismatchAt path (b₁.instantiate1 x) (b₂.instantiate1 x)
  | _, _ => pure ()
  let fa := a.getAppFn.constName?
  let fb := b.getAppFn.constName?
  if fa != fb || a.getAppNumArgs != b.getAppNumArgs || fa.isNone then return ← expected
  let step ← markerStep a
  let path := if fa == some ``LHL.Vcgen.Rest then [] else
    match step with
    | some s => s :: path
    | none => path
  for (x, y) in a.getAppArgs.zip b.getAppArgs do
    unless ← withNewMCtxDepth (isDefEq x y) do
      return ← mismatchAt path x y
  return path.reverse

/-- Run the ELPI query of a body, check its conditions against `vcj`, elaborate the skeleton;
    returns the residual goals with their tags. -/
unsafe def proveBody (cert : Cert) (prog : Expr) (b : VcBody) (query : String) :
    TacticM (Array (MVarId × String)) := do
  let aux := `LambdaHoare.Proof.auxProg
  let sol ← withoutModifyingEnv do
    addDecl (Declaration.defnDecl
      (mkDefinitionValEx aux [] (mkConst ``LHL.Program) prog ReducibilityHints.abbrev
        DefinitionSafety.safe []))
    let sols ← Elpi.query lh_proof query 1000000000000
    match sols.head? with
    | some (.ok sol) => pure sol
    | some (.error e) => throwError (← elpiError vcgenMethod cert.name prog s!"{e}")
    | none => throwError "lh_vcgen: no clause applies to the body of {b.proc}"
  let some vcSrc := (sol.get? "Vc" : Option String) | throwError "lh_vcgen: no conditions"
  let some pfSrc := (sol.get? "Pf" : Option String) | throwError "lh_vcgen: no skeleton"
  let tagsSrc := (sol.get? "Tags" : Option String).getD ""
  let mut tags : Std.HashMap String String := {}
  for kv in tagsSrc.splitOn ";" do
    match kv.splitOn "=" with
    | [k, v] => tags := tags.insert s!"lhV{k}" v
    | _ => pure ()
  if (← getBoolOption `lh.print_term) then
    logInfo m!"lh_vcgen conditions for {b.proc}:\n{vcSrc}\nskeleton:\n{pfSrc}"
  let g := b.goal
  -- the conditions ELPI computed, checked against LHL's `vcj` before any proof is built
  let (vcE, ok) ← g.withContext do
    let stx ← parseTerm vcSrc
    let vcE ← Term.TermElabM.run' (do
      let e ← Term.elabTerm stx (some (mkSort .zero))
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e)
    let t ← instantiateMVars (← g.getType)
    let inner := if t.isAppOfArity ``LHL.Vcgen.InProc 2 then t.appArg! else t
    let t0 ← IO.monoMsNow
    let ok ← isDefEq vcE inner
    trace[lh.proof] "{b.proc}: the ELPI conditions {if ok then "agree" else "disagree"} with LHL.Vcgen.vcj"
    trace[lh.bench] "{b.proc}: defeq {(← IO.monoMsNow) - t0} ms, conditions {vcSrc.length} chars, skeleton {pfSrc.length} chars"
    pure (vcE, ok)
  unless ok do
    let path ← g.withContext do
      let t ← instantiateMVars (← g.getType)
      let inner := if t.isAppOfArity ``LHL.Vcgen.InProc 2 then t.appArg! else t
      mismatchAt [] vcE inner
    throwError "lh_vcgen: vc mismatch at {"/".intercalate (b.proc :: path)}: an ELPI clause of elpi/lh_vcgen.elpi disagrees with LHL.Vcgen.vcj (LHL/Vcgen/Vcgen.lean:L516); LHL wins"
  let g ← g.replaceTargetDefEq vcE
  setGoals [g]
  let stx ← parseTerm pfSrc
  let mvs ← g.withContext do
    let (e, mvs) ← elabTermWithHoles stx vcE `lh_vcgen
    g.assign e
    pure mvs
  let mut out := #[]
  for mv in mvs do
    let n := (← mv.getTag).toString
    let tag := tags.getD n s!"{b.proc}.?"
    mv.setTag (tag.toName)
    out := out.push (mv, tag)
  return out

/-- Close a residual goal with LHL's VCGen tactics: the locals unfolded, every hypothesis
    reverted, `vc_gen`, `vc_intros`, then `first | vc_arith | omega | simp_all` on each goal left,
    then the `using` tactic. -/
def closeVc (locals : Array Name) (own : Array Name) (g : MVarId) (usingTac? : Option Syntax) :
    TacticM (Except String String) := do
  let lets := ", ".intercalate (locals.toList.map toString)
  let clr := " ".intercalate (locals.toList.reverse.map toString)
  let owns := ", ".intercalate (own.toList.map toString)
  let pre := s!"((try apply LambdaHoare.Vcgen.eq_ok_of_okThen); (try simp only [{lets}] at *); (try clear {clr}); lh_revert_all; " ++
    s!"(try vc_gen [{owns}]); (try vc_intros); (try vc_entry))"
  let fin := "all_goals first | (vc_arith; done) | omega | simp_all"
  for (tac, label) in [(s!"{pre}; {fin}", "vc_arith | omega | simp_all")] do
    if ← closes g s!"set_option linter.unusedSimpArgs false in ({tac})" then return .ok label
  if let some u := usingTac? then
    let s ← saveState
    try
      setGoals [g]
      runTac s!"set_option linter.unusedSimpArgs false in ({pre}; all_goals try (first | (vc_arith; done) | omega))"
      for g' in ← getUnsolvedGoals do
        setGoals [g']
        evalTactic u
        unless (← getUnsolvedGoals).isEmpty do throwError "using: goals left"
      return .ok "using"
    catch _ => s.restore
  return .error (toString (← ppGoal g))

-- @tg: implements:: [[openspec:lh-vcgen#lh_vcgen proves LHL.Vcgen.ProgramProvable]]
-- @tg: implements:: [[openspec:lh-vcgen#One certificate for every method]]
-- @tg: implements:: [[openspec:lh-vcgen#Structured VCGen errors]]
/-- The tactic. -/
unsafe def run (certId? : Option Syntax) (usingTac? : Option Syntax) : TacticM Unit := do
  let g ← getMainGoal
  let tgt ← instantiateMVars (← g.getType)
  unless tgt.isAppOfArity ``LHL.Vcgen.ProgramProvable 2 do
    throwError "lh_vcgen: the goal is not LHL.Vcgen.ProgramProvable S P"
  let prog := tgt.appArg!
  let cert ← match certId? with
    | some id => do
      let n ← realizeGlobalConstNoOverloadWithInfo id
      Cert.read n "lh_vcgen" "vcgen" tgt id.getId
    | none => pure { name := "none" }
  let (annE, invsE) ← annotsOf cert
  let annS ← Term.exprToSyntax annE
  let invsS ← Term.exprToSyntax invsE
  evalTactic (← `(tactic| refine LHL.Vcgen.ProgramProvable.intro $annS $invsS [] ?_ ?_))
  let [gProcs, gMain] ← getGoals | throwError "lh_vcgen: unexpected goals after splitting"
  let mut todo : Array (MVarId × String) := #[]
  let others := cert.procs.filter (·.name != "main")
  setGoals [gProcs]
  runTac "intro x hx hfind"
  runTac "set_option linter.unusedSimpArgs false in simp only [List.mem_cons, List.not_mem_nil, or_false] at hx"
  unless (← getGoals).isEmpty do
    if others.size == 1 then
      runTac "subst hx"
    else
      runTac s!"rcases hx with {" | ".intercalate (others.toList.map fun _ => "rfl")}"
  for (pc, gp) in others.zip (← getGoals).toArray do
    setGoals [gp]
    runTac "intro proc hp ⟨γ, vs⟩ hpre harity"
    runTac "cases hp"
    todo := todo.push (← getMainGoal, pc.name)
  setGoals [gMain]
  runTac "refine ⟨_, rfl, fun σ₀ hentry hpre => ?_⟩"
  let gm ← entryLengths prog (← getMainGoal)
  todo := todo.push (gm, "main")
  let own := ((← ownDefs tgt) ++ (← ownDefs annE) ++ (← ownDefs invsE) ++
    #[``LHL.Contract.returning, ``LHL.Contract.void]).toList.eraseDups.toArray
  let mut residuals : Array (MVarId × String × String × Array Name) := #[]
  let mut leaves := 0
  for (bg, p) in todo do
    let (b, q) ← prepareVc cert bg p
    let rs ← proveBody cert prog b q
    leaves := leaves + rs.size
    for (r, tag) in rs do residuals := residuals.push (r, tag, p, b.locals)
  trace[lh.proof] "{residuals.size} residual goals: {", ".intercalate (residuals.toList.map (·.2.1))}"
  unless lh.discharge.get (← getOptions) do
    setGoals (residuals.toList.map (·.1))
    return
  let mut failed : Array Failure := #[]
  let mut closedBy : Std.HashMap String Nat := {}
  for (r, tag, proc, locals) in residuals do
    match ← closeVc locals own r usingTac? with
    | .ok tac => closedBy := closedBy.insert tac (closedBy.getD tac 0 + 1)
    | .error goal => failed := failed.push (locateVc cert.name proc tag goal)
  trace[lh.proof] "{residuals.size} residual goals, {failed.size} not closed; closed by: {", ".intercalate (closedBy.toList.map fun (t, n) => s!"{t} {n}")}"
  unless failed.isEmpty do
    throwError (← failureMessage vcgenMethod usingTac? failed)
  setGoals []

/-- `lh_goal_tags`: the tags of the goals left (after `set_option lh.discharge false in lh_vcgen`). -/
elab "lh_goal_tags" : tactic => do
  let tags ← (← getGoals).mapM fun g => return toString (← g.getTag)
  logInfo m!"{", ".intercalate tags}"

/-- `lh_vcgen_close (using tac)?`: close the goals `lh_vcgen` left (after
    `set_option lh.discharge false`) as it would have: the `lh_*` locals unfolded, LHL's
    `vc_gen`, then `first | vc_arith | omega | simp_all`, then the `using` tactic. -/
syntax (name := lhVcgenClose) "lh_vcgen_close" (" using " tacticSeq)? : tactic

@[tactic lhVcgenClose] def evalLhVcgenClose : Tactic := fun stx => do
  let tac := if stx[1].getNumArgs > 0 then some stx[1][1] else none
  let mut failed : Array String := #[]
  for g in ← getGoals do
    if ← g.isAssigned then continue
    let (locals, own) ← g.withContext do
      let mut locals : Array Name := #[]
      let mut own : Array Name := #[``LHL.Contract.returning, ``LHL.Contract.void]
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        own := own ++ (← ownDefs (← instantiateMVars d.type))
        if let some v := d.value? then
          if d.userName.toString.startsWith "lh_" then
            locals := locals.push d.userName
            own := own ++ (← ownDefs (← instantiateMVars v))
      pure (locals, own.toList.eraseDups.toArray)
    match ← closeVc locals own g tac with
    | .ok _ => pure ()
    | .error _ => failed := failed.push (toString (← g.getTag))
  unless failed.isEmpty do
    throwError "lh_vcgen_close: not closed: {", ".intercalate failed.toList}"
  setGoals []

syntax (name := lhVcgen) "lh_vcgen" (" cert:=" ident)? (" using " tacticSeq)? : tactic

@[tactic lhVcgen] unsafe def evalLhVcgen : Tactic := fun stx => do
  let cert := if stx[1].getNumArgs > 0 then some stx[1][1] else none
  let tac := if stx[2].getNumArgs > 0 then some stx[2][1] else none
  let h0 ← IO.getNumHeartbeats
  run cert tac
  trace[lh.bench] "heartbeats {((← IO.getNumHeartbeats) - h0) / 1000}"

end LambdaHoare.Vcgen
