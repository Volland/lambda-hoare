import LambdaHoare.Run

/-!
# `lh_refute`

`lh_refute` closes a goal `¬ LHL.Holds S P` from one run of `P`'s `main` that faults or ends in an
exit `S.post` rejects. ELPI (`elpi/lh_search.elpi`) searches entry states and havoc oracles over a
small domain enlarged by the constants of `P` and `S`, smallest total absolute value first, and
runs each on the M1 mirror. A find becomes the term

```
LHL.Interp.not_holds_of_runRefutes (n := n) (hs := hs) (σ₀ := σ₀) (bad := bad)
  rfl hentry hpre hbad (by decide +kernel)
```

which Lean elaborates against the goal: the kernel replays the run by `decide`. The term uses only
`Init`, `LHL.Core`, `LHL.Interp.Sound` and the program's module, so it splices into any arm's
`_not_ok` template. A failed search says what it searched and never that the program is correct.

Options: `(fuel := N)` caps `run`'s fuel (default 10000), `(timeout := S)` the search's wall
clock in seconds (default 10), `(trace := true)` prints the domain and the counters.
`lh_refute using tac` proves the postcondition witness with `tac` when tiers 1 and 2 fail.
`lh_refute?` also prints the term as Lean text (for task templates).
-/

open Elpi.Cmd

-- The ELPI program of `lh_refute`: the execution layer, assertion reflection and the search.
elpi_program lh_refute_elpi
elpi_accumulate lh_refute_elpi lp%{ accumulate lean. }%
elpi_accumulate lh_refute_elpi file "../elpi/lh_ast.elpi"
elpi_accumulate lh_refute_elpi file "../elpi/lh_reflect.elpi"
elpi_accumulate lh_refute_elpi file "../elpi/lh_eval.elpi"
elpi_accumulate lh_refute_elpi file "../elpi/lh_bigstep.elpi"
elpi_accumulate lh_refute_elpi file "../elpi/lh_show.elpi"
elpi_accumulate lh_refute_elpi file "../elpi/lh_assn.elpi"
elpi_accumulate lh_refute_elpi file "../elpi/lh_search.elpi"

namespace LambdaHoare.Refute

open Lean Elab Tactic Meta

/-! ## Bounded decisions (search only)

When a postcondition has no `Decidable` instance (an unbounded `∃ i l` over `Nat`, say), the search
still has to tell a bad exit from a good one. `BDec p` answers with a `Bool` and no proof:
quantifiers over `Nat` range over `0 .. natBound - 1`, over `Int` over `-intBound .. intBound`.
It is a heuristic for the search only and never appears in a proof term: the postcondition
witness of such a find is proved by tier 2 or by the `using` tactic, and the kernel checks it. -/

/-- A Boolean guess at `p`, exact where `p` is decidable, bounded where it quantifies. -/
class BDec (p : Prop) where
  bdec : Bool

/-- The range of `Nat` quantifiers in a bounded decision. -/
def natBound : Nat := 8
/-- The range of `Int` quantifiers in a bounded decision. -/
def intBound : Nat := 32

instance (priority := high) bdecOfDecidable (p : Prop) [Decidable p] : BDec p := ⟨decide p⟩
instance bdecAnd (p q : Prop) [BDec p] [BDec q] : BDec (p ∧ q) := ⟨BDec.bdec p && BDec.bdec q⟩
instance bdecOr (p q : Prop) [BDec p] [BDec q] : BDec (p ∨ q) := ⟨BDec.bdec p || BDec.bdec q⟩
instance bdecNot (p : Prop) [BDec p] : BDec (¬ p) := ⟨!BDec.bdec p⟩
instance bdecIff (p q : Prop) [BDec p] [BDec q] : BDec (p ↔ q) := ⟨BDec.bdec p == BDec.bdec q⟩
instance bdecImp (p q : Prop) [BDec p] [BDec q] : BDec (p → q) := ⟨!BDec.bdec p || BDec.bdec q⟩
instance bdecExistsNat (P : Nat → Prop) [∀ x, BDec (P x)] : BDec (∃ x, P x) :=
  ⟨(List.range natBound).any fun x => BDec.bdec (P x)⟩
instance bdecForallNat (P : Nat → Prop) [∀ x, BDec (P x)] : BDec (∀ x, P x) :=
  ⟨(List.range natBound).all fun x => BDec.bdec (P x)⟩
instance bdecExistsInt (P : Int → Prop) [∀ x, BDec (P x)] : BDec (∃ x, P x) :=
  ⟨(List.map (fun k : Nat => (k : Int) - (intBound : Int)) (List.range (2 * intBound + 1))).any fun x => BDec.bdec (P x)⟩
instance bdecForallInt (P : Int → Prop) [∀ x, BDec (P x)] : BDec (∀ x, P x) :=
  ⟨(List.map (fun k : Nat => (k : Int) - (intBound : Int)) (List.range (2 * intBound + 1))).all fun x => BDec.bdec (P x)⟩

/-- `set_option lh_refute.timing true` logs the search's wall time (for `bench/refute_tasks.py`). -/
register_option lh_refute.timing : Bool := {
  defValue := false
  descr := "lh_refute: log the wall time of the search"
}

/-- The options of one `lh_refute` call. -/
structure Config where
  fuel : Nat := 10000
  timeout : Nat := 10
  trace : Bool := false
  deriving Inhabited

/-- One option: `(fuel := N)`, `(timeout := S)` or `(trace := b)`. -/
syntax lhRefuteOpt := " (" ident " := " term ")"
syntax (name := lhRefute) "lh_refute" (lhRefuteOpt)* (" using " tacticSeq)? : tactic
syntax (name := lhRefuteQ) "lh_refute?" (lhRefuteOpt)* (" using " tacticSeq)? : tactic

/-- The ELPI step budget of one search (resolution steps; the wall clock stops it first). -/
def searchSteps : Nat := 1000000000000

private def strLit (s : String) : String := (repr s).pretty

/-- `{ name := "x" }` → `"x"`, for readable messages. -/
partial def shortNames (s : String) : String :=
  match s.splitOn "{ name := " with
  | [] => s
  | first :: rest =>
    rest.foldl (init := first) fun acc part =>
      match part.splitOn " }" with
      | nm :: tl => acc ++ nm ++ " }".intercalate tl
      | [] => acc ++ part

/-- The Lean source of a term: its full name when it is a constant, else its printing. -/
def srcOf (e : Expr) : MetaM String := do
  if e.isConst then return e.constName!.toString
  let f ← withOptions (fun o => (o.set `pp.fullNames true).set `pp.funBinderTypes true) (ppExpr e)
  return s!"({f.pretty 100000})"

/-- The definitions of the spec's own module that `pre` and `post` reach: what the witness and
precondition tactics unfold (`LenIs`, `IsMax`, `Sorted`, `at!`, the spec itself, …). -/
partial def specDefs (s : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let roots := s.getUsedConstants
  let core (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some i =>
      let m := env.header.moduleNames[i.toNat]!
      m == `LHL.Core || m == `LHL.Notation || (`Init).isPrefixOf m || (`Std).isPrefixOf m ||
        (`Lean).isPrefixOf m
    | none => false
  let some root := roots.find? (fun n => (env.find? n).any (·.isDefinition) && !core n)
    | return #[]
  let ns := root.getPrefix
  let rec go (todo : List Name) (seen : NameSet) (acc : Array Name) : Array Name :=
    match todo with
    | [] => acc
    | n :: rest =>
      if seen.contains n then go rest seen acc else
      match env.find? n with
      | some (.defnInfo d) =>
        if n.getPrefix == ns then
          let nexts := d.value.getUsedConstants.toList.filter (·.getPrefix == ns)
          go (nexts ++ rest) (seen.insert n) (acc.push n)
        else go rest (seen.insert n) acc
      | _ => go rest (seen.insert n) acc
  return go roots.toList {} #[]

/-- Give every node of a generated syntax tree the position of `ref`: the source was parsed from a
string, whose offsets mean nothing in the user's file. -/
partial def atRef (ref : Syntax) : Syntax → Syntax
  | .node _ k args => .node (SourceInfo.fromRef ref) k (args.map (atRef ref))
  | .atom _ v => .atom (SourceInfo.fromRef ref) v
  | .ident _ raw v pre => .ident (SourceInfo.fromRef ref) raw v pre
  | .missing => .missing

/-- Parse a generated term. -/
def parseSrc (src : String) : TacticM (Except String Syntax) := do
  match Parser.runParserCategory (← getEnv) `term src with
  | .ok s => return .ok (atRef (← getRef) s)
  | .error e => return .error s!"cannot parse: {e}"

/-- The program and the programs it is built from (`{ arrayMax with … }`): what `simp` unfolds to
read the array declarations in `hentry`. -/
partial def progDefs (p : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let isProg (n : Name) : MetaM Bool := do
    match env.find? n with
    | some (.defnInfo d) => return d.type.isConstOf ``LHL.Program
    | _ => return false
  let mut todo := p.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut acc := #[]
  while true do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      if ← isProg n then
        acc := acc.push n
        if let some (.defnInfo d) := env.find? n then todo := d.value.getUsedConstants.toList ++ todo
  return acc

/-- Parse and elaborate `src` (against `ty?`), errors as exceptions; the state is restored and
the error returned on any failure, including a logged error. -/
def elabSrc (src : String) (ty? : Option Expr) : TacticM (Except String Expr) := do
  let stx ← match ← parseSrc src with
    | .ok s => pure s
    | .error e => return .error e
  let s ← saveState
  let msgs := (← getThe Core.State).messages
  let fail (m : String) : TacticM (Except String Expr) := do
    s.restore; modifyThe Core.State ({ · with messages := msgs }); return .error m
  try
    let e ← Term.withoutErrToSorry do
      let e ← Term.elabTermEnsuringType stx ty?
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let newMsgs := (← getThe Core.State).messages
    if newMsgs.hasErrors && !msgs.hasErrors then
      let errs ← newMsgs.toList.filterMapM fun m =>
        if m.severity == .error then return some (← m.data.toString) else return none
      return ← fail ("\n".intercalate errs)
    if e.hasSorry || e.hasExprMVar then return ← fail "the term has holes"
    return .ok e
  catch ex => fail (← ex.toMessageData.toString)

def tryElab (src : String) (ty? : Option Expr) : TacticM (Option Expr) := do
  match ← elabSrc src ty? with
  | .ok e => return some e
  | .error _ => return none

/-- The output of the search: `key value` lines. -/
def parseOut (out : String) : Std.HashMap String String := Id.run do
  let mut m : Std.HashMap String String := {}
  for l in out.splitOn "\n" do
    match l.splitOn " " with
    | k :: rest => if !m.contains k then m := m.insert k (" ".intercalate rest)
    | [] => pure ()
  return m

/-- `(by dsimp only [defs]; …)` prefix, or nothing when the spec has no definitions. -/
def dsimpPrefix (defs : String) : String :=
  if defs.isEmpty then "" else s!"(try dsimp only [{defs}]); "

/-- The text of a failed search. -/
-- @tg: implements:: [[openspec:lh-refute#Honest failure reports]]
def failureText (head goal : String) (m : Std.HashMap String String) : String :=
  let g k := (m.get? k).getD "?"
  let ms := (g "ms").toNat?.getD 0
  let secs := s!"{ms / 1000}.{(ms % 1000) / 100} s"
  let unchecked := if g "unchecked" == "0" then "" else
    s!", {g "unchecked"} exits unchecked (no postcondition decider)"
  s!"lh_refute: {head}\n" ++
  s!"  rule:     search (decisions#Refutation search with harvested constants)\n" ++
  s!"  goal:     {goal}\n" ++
  s!"  domain:   ints {g "domain"}; array lengths 0..4; at most {g "havocmax"} havoc choices per run\n" ++
  s!"  harvest:  program {g "harvest.program"}, spec {g "harvest.spec"}, BitVec widths {g "widths"}\n" ++
  s!"  searched: {g "tried"} candidates up to |·| = {g "reached"} ({g "filtered.elpi"} filtered by pre (elpi), " ++
  s!"{g "filtered.lean"} filtered by pre (lean), {g "blocked"} blocked by assume, {g "oof"} out of fuel{unchecked}), " ++
  s!"fuel ≤ {g "fuelcap"}, timeout {(g "timeout").toNat?.getD 0 / 1000} s, {secs}\n" ++
  s!"  doc:      tg.md/architecture/refutations.md#Reading a failed search\n" ++
  "This does not mean the program is correct."

/-- The precondition, unfolded, as a message (`σ` its state). -/
def preText (s : Expr) (defs : Array Name) : MetaM String := do
  withLocalDeclD `σ (mkConst ``LHL.State) fun σ => do
    let e := mkApp2 (mkConst ``LHL.Spec.pre) s σ
    let e ← deltaExpand e (fun n => defs.contains n || (s.isConst && n == s.constName!))
    let e ← instantiateMVars (← Core.betaReduce e)
    let e ← match ← unfoldDefinition? e with
      | some e' => pure e'
      | none => pure e
    let e ← whnfCore e
    return shortNames (toString (← ppExpr (← Core.betaReduce e)))

/-- What the kernel's run says, for a mirror disagreement. -/
def kernelSays (runSrc : String) : TacticM String := do
  let r b := s!"(by decide +kernel : LHL.Interp.runRefutes {runSrc} (fun _ => {b}) = true)"
  if (← tryElab (r "false") none).isSome then return "fault"
  if (← tryElab (r "true") none).isSome then return "ok"
  return "no exit (blocked or out of fuel)"

/-- Run `lh_refute` on the main goal. `prog` is the ELPI program (a test swaps it). -/
-- @tg: implements:: [[openspec:lh-refute#Refutation through the verified interpreter]]
-- @tg: implements:: [[openspec:lh-refute#Refutations stay in every arm's scope]]
def run (prog : Elpi.ProgramRef) (cfg : Config) (usingTac : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq))
    (printTerm : Bool) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let shapeErr : TacticM Unit := throwError
    "lh_refute: the goal is not of the form ¬ LHL.Holds S P\n  goal: {ty}"
  let some inner := ty.not? | shapeErr
  unless inner.isAppOfArity ``LHL.Holds 2 do shapeErr
  let s := inner.appFn!.appArg!
  let p := inner.appArg!
  let sSrc ← srcOf s
  let pSrc ← srcOf p
  let pConst := ", ".intercalate ((← progDefs p).toList.map toString)
  let pShort := if p.isConst then p.constName!.getString! else pSrc
  let defs ← specDefs s
  let defsSrc := ", ".intercalate (defs.toList.map toString)
  let dsimpT := dsimpPrefix defsSrc
  let goalTxt := shortNames (toString (← ppExpr ty))
  -- Lean deciders, checked here so that ELPI only elaborates sources that elaborate; the `pre`
  -- decider is the fallback of ELPI's reflected precondition filter
  -- @tg: implements:: [[openspec:lh-refute#Precondition filtering]]
  let preDec := s!"(fun σ => @decide (LHL.Spec.pre {sSrc} σ) (by {dsimpT}infer_instance) : LHL.State → Bool)"
  let postDec := s!"(fun σ e => @decide (¬ LHL.Spec.post {sSrc} σ e) (by {dsimpT}infer_instance) : LHL.State → LHL.Exit → Bool)"
  let preDec := if (← tryElab preDec none).isSome then preDec else ""
  let boundedDec := s!"(fun σ e => @LambdaHoare.Refute.BDec.bdec (¬ LHL.Spec.post {sSrc} σ e) (by {dsimpT}infer_instance) : LHL.State → LHL.Exit → Bool)"
  let (postDec, postMode) ←
    if (← tryElab postDec none).isSome then pure (postDec, "decidable")
    else if (← tryElab boundedDec none).isSome then pure (boundedDec, "bounded")
    else pure ("", "none")
  let q := s!"lh.refute.search \{\{{pSrc}}} \{\{LHL.Spec.pre {sSrc}}} \{\{LHL.Spec.post {sSrc}}} " ++
    s!"{strLit pConst} [{", ".intercalate (defs.toList.map fun n => strLit n.toString)}] " ++
    s!"{strLit preDec} {strLit postDec} {cfg.fuel} {cfg.timeout * 1000} Out"
  let out ← do
    let sols ← Elpi.query prog q searchSteps
    match sols.head? with
    | some (.ok sol) =>
      match (sol.get? "Out" : Option String) with
      | some o => pure o
      | none => throwError "lh_refute: the search returned no report"
    | some (.error e) => throwError "lh_refute: search error: {e}"
    | none => throwError "lh_refute: the search failed (no clause applies)"
  let m := parseOut out
  let g k := (m.get? k).getD ""
  if lh_refute.timing.get (← getOptions) then
    logInfo m!"lh_refute timing: search {g "ms"} ms, candidates {g "tried"}, reached {g "reached"}"
  if cfg.trace then
    logInfo m!"lh_refute trace\n  domain:   ints {g "domain"}; array lengths 0..4\n  harvested: program {g "harvest.program"}, spec {g "harvest.spec"}, BitVec widths {g "widths"}\n  pre:      {g "premode"}\n  post:     {postMode}\n  searched: {g "tried"} candidates ({g "filtered.elpi"} filtered by pre (elpi), {g "filtered.lean"} filtered by pre (lean), {g "blocked"} blocked by assume, {g "oof"} out of fuel), fuel ≤ {g "fuelcap"}"
  match g "status" with
  | "pre_undecidable" =>
    throwError "lh_refute: precondition is not decidable (no ELPI reflection, no Decidable instance): {← preText s defs}\n  doc:      tg.md/architecture/refutations.md#Reading a failed search\nThis does not mean the program is correct."
  | "exhausted" => throwError (failureText "no counterexample found" goalTxt m)
  | "timeout" => throwError (failureText s!"timeout after {cfg.timeout} s" goalTxt m)
  | "found" => pure ()
  | st => throwError "lh_refute: unexpected search status {st}\n{out}"
  -- the counterexample
  let sigma := s!"({g "sigma"})"
  let n := g "fuel"
  let hs := g "oracle"
  let body := s!"(match LHL.findProc ({pSrc}).procs ({pSrc}).main with | some q => q.body | none => LHL.Cmd.skip)"
  let runSrc := s!"(LHL.Interp.run {n} (LHL.Program.table {pSrc}) {body} {sigma} {hs})"
  let outcome := g "outcome"
  let isFault := outcome.startsWith "fault"
  let elpiSays := if isFault then outcome.drop "fault ".length else "ok"
  -- @tg: implements:: [[openspec:lh-refute#Kernel replay is the reference]]
  let replay := s!"(by decide +kernel : LHL.Interp.runRefutes {runSrc} (fun _ => {if isFault then "false" else "true"}) = true)"
  if (← tryElab replay none).isNone then
    throwError "lh_refute: mirror disagreement: ELPI says {elpiSays}, kernel run says {← kernelSays runSrc} ({pShort}, oracle {hs}, fuel {n})"
  let simpSet := if defsSrc.isEmpty then "LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd"
    else s!"{defsSrc}, LHL.State.gv, LHL.State.lv, LHL.State.arr, LHL.upd"
  let dsimpOnly := if defsSrc.isEmpty then "skip" else s!"dsimp only [{defsSrc}]"
  let hpre := s!"(by first | trivial | decide | ({dsimpOnly}; decide) | (simp [{simpSet}] <;> decide) | (simp [{simpSet}]; done) | (simp [{simpSet}] <;> omega))"
  let head := s!"LHL.Interp.not_holds_of_runRefutes (n := {n}) (hs := {hs}) (σ₀ := {sigma})"
  let tail := "(by decide +kernel)"
  let entry := g "hentry"
  -- @tg: implements:: [[openspec:lh-refute#Postcondition witness]]
  let obs := g "obs"
  let hbad2 := s!"(by intro e hb hpost; simp only [decide_eq_true_eq] at hb; (try {dsimpOnly} at hpost); first | omega | (simp_all [{simpSet}]; done) | (simp_all [{simpSet}] <;> omega) | (simp_all [{simpSet}] <;> decide))"
  let inst := s!"(by {dsimpT}infer_instance : Decidable (¬ LHL.Spec.post {sSrc} {sigma} e))"
  let tiers : List (Nat × String) :=
    if isFault then [(0, s!"{head} (bad := fun _ => false) rfl {entry} {hpre} (fun _ h => nomatch h) {tail}")]
    else [(1, s!"{head} (bad := fun e => @decide _ {inst}) rfl {entry} {hpre} (fun e h => @of_decide_eq_true _ {inst} h) {tail}"),
          (2, s!"{head} (bad := {obs}) rfl {entry} {hpre} {hbad2} {tail}")]
  let mut done := false
  for (tier, src) in tiers do
    match ← elabSrc src (some ty) with
    | .ok e =>
      goal.assign e
      replaceMainGoal []
      if printTerm then logInfo m!"{src}"
      if cfg.trace then logInfo m!"lh_refute: witness tier {tier}"
      done := true
      break
    | .error err =>
      if cfg.trace then logInfo m!"lh_refute: tier {tier} rejected: {err}"
  if done then return
  -- tier 3: the user's tactic proves the witness
  let cex := s!"entry {g "entry"}, oracle {hs}, fuel {n}, exit {g "final"}"
  let hbadTy := s!"∀ e, ({obs}) e = true → ¬ LHL.Spec.post {sSrc} {sigma} e"
  match usingTac with
  | none =>
    if isFault then
      throwError "lh_refute: the refutation term was rejected for a fault ({elpiSays}) at {cex}\n  this is a bug in lh_refute's term construction (hentry or hpre)"
    throwError "lh_refute: postcondition witness needs a proof (tier 3)\n  counterexample: {cex}\n  goal: {shortNames hbadTy}\n  write `lh_refute using <tactic>` with a tactic that closes this goal"
  | some tac =>
    let src := s!"{head} (bad := {obs}) rfl {entry} {hpre} ?hbad {tail}"
    let stx ← match ← parseSrc src with
      | .ok s => pure s
      | .error e => throwError "lh_refute: {e}"
    let (e, holes) ← elabTermWithHoles stx ty `lh_refute (allowNaturalHoles := false)
    let gs ← holes.filterM fun h => return !(← h.isAssigned)
    setGoals gs
    evalTactic tac
    unless (← getGoals).isEmpty do
      throwError "lh_refute: the `using` tactic left goals for the postcondition witness"
    goal.assign e
    setGoals []
    if printTerm then
      logInfo m!"{head} (bad := {obs}) rfl {entry} {hpre} (by {tac.raw.reprint.getD ""}) {tail}"
    if cfg.trace then logInfo m!"lh_refute: witness tier 3"

/-- Read the options of a call. -/
def config (opts : Array Syntax) : TacticM Config := do
  let mut c : Config := {}
  for o in opts do
    let key := o[1].getId.toString
    let v := o[3]
    match key with
    | "fuel" => c := { c with fuel := v.isNatLit?.getD c.fuel }
    | "timeout" => c := { c with timeout := v.isNatLit?.getD c.timeout }
    | "trace" => c := { c with trace := v.isOfKind ``Lean.Parser.Term.trueVal || v.getId == `true }
    | k => throwErrorAt o[1] "lh_refute: unknown option {k} (expected fuel, timeout or trace)"
  return c

@[tactic lhRefute] def elabLhRefute : Tactic := fun stx => do
  let cfg ← config stx[1].getArgs
  let tac := if stx[2].isNone then none else some ⟨stx[2][1]⟩
  run lh_refute_elpi cfg tac false

@[tactic lhRefuteQ] def elabLhRefuteQ : Tactic := fun stx => do
  let cfg ← config stx[1].getArgs
  let tac := if stx[2].isNone then none else some ⟨stx[2][1]⟩
  run lh_refute_elpi cfg tac true

end LambdaHoare.Refute
