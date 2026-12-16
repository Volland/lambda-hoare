import LambdaHoare.Exec
import LHL.Interp.Sound

/-!
# `lh_refute`

`lh_refute (fuel := N) (timeout := S) (trace := b)` closes a goal `¬ LHL.Holds S P` with a
counterexample. ELPI (`elpi/lh_search.elpi`) builds the search domain from constants harvested
from `P` and `S`, enumerates entry states and havoc choices by total absolute value, filters by
`S.pre` when it can read it, and runs each candidate on the execution layer (M1). This driver
reads the candidates in order, counts them, keeps the wall-clock limit, decides `S.pre` and
`S.post` with Lean's `Decidable` instances when ELPI cannot, and stops at the first candidate
that faults or breaks the postcondition. ELPI then builds the proof term

  `LHL.Interp.not_holds_of_runRefutes (n := n) (hs := hs) (σ₀ := σ₀) (bad := bad)
     rfl hentry hpre hbad (by decide)`

and elaborates it against the goal: the kernel replays the run by `decide`. Untrusted: only the
kernel's check makes the theorem, and a failed search proves nothing and claims nothing.

`lh_refute using tac` adds a tactic for the postcondition witness when the postcondition has no
`Decidable` instance (tier 3); `lh_refute?` also prints the proof term as Lean source.
-/

namespace LambdaHoare.Refute

open Lean Meta Elab Tactic

/-- The entry state ELPI puts for `σ` when it reads a precondition. Never in a proof. -/
opaque entryMark : LHL.State := ⟨⟨fun _ => 0, fun _ => []⟩, fun _ => 0⟩

end LambdaHoare.Refute

open Elpi.Cmd

elpi_program lh_refute
elpi_accumulate lh_refute lp%{ accumulate lean. }%
elpi_accumulate lh_refute file "../elpi/lh_ast.elpi"
elpi_accumulate lh_refute file "../elpi/lh_reflect.elpi"
elpi_accumulate lh_refute file "../elpi/lh_eval.elpi"
elpi_accumulate lh_refute file "../elpi/lh_bigstep.elpi"
elpi_accumulate lh_refute file "../elpi/lh_show.elpi"
elpi_accumulate lh_refute file "../elpi/lh_search.elpi"

namespace LambdaHoare.Refute

open Lean Meta Elab Tactic

/-- The ELPI step budget of one search (resolution steps, not LHL fuel). -/
def searchSteps : Nat := 100000000000

structure Opts where
  fuel : Nat := 10000
  timeout : Nat := 10
  trace : Bool := false
  deriving Inhabited

/-- The header of a search: the domain, what was harvested, how `pre` is decided. -/
structure Header where
  dom : List Int
  pc : List Int
  sc : List Int
  ws : List Int
  pre : String
  havocs : Int
  max : Int
  sched : List Nat
  ints : List String
  arrays : List String
  /-- Arrays with more cells than the search builds (`lh.search.maxcells`): nothing is run. -/
  big : List (String × Int)
  deriving FromJson, Inhabited

/-- One candidate run reported by ELPI. -/
structure Run where
  k : Nat
  c : Nat := 0
  g : List (String × Int)
  a : List (String × List Int)
  f : Nat := 0
  hs : List Int := []
  o : String := ""
  deriving FromJson, Inhabited

structure Stats where
  runs : Nat := 0
  preElpi : Nat := 0
  preLean : Nat := 0
  blocked : Nat := 0
  oof : Nat := 0
  fuelMax : Nat := 0
  level : Nat := 0
  deriving Inhabited

/-- How the postcondition witness was built. -/
inductive Tier where
  | fault
  | dec
  | obs (tier : Nat) (bad hbad : String)
  deriving Inhabited

def Tier.num : Tier → Nat
  | .fault => 0
  | .dec => 1
  | .obs t _ _ => t

/-- Why the search stopped without a counterexample. -/
inductive Stop where
  | exhausted
  | timeout
  | streamEnd
  deriving Inhabited, BEq

def faultName : LHL.Fault → String
  | .divisionByZero => "divisionByZero"
  | .moduloByZero => "moduloByZero"
  | .readOutOfBounds => "readOutOfBounds"
  | .writeOutOfBounds => "writeOutOfBounds"
  | .assertionFailed => "assertionFailed"
  | .noReturnValue => "noReturnValue"
  | .undefinedProcedure => "undefinedProcedure"

/-- The entry state of a candidate, as a value (for the compiled deciders and interpreter). -/
def mkState (gs : List (String × Int)) (ars : List (String × List Int)) : LHL.State :=
  { glob := { vars := fun x => (gs.lookup x.name).getD 0, arrs := fun a => (ars.lookup a.name).getD [] },
    loc := fun _ => 0 }

/-- LHL's own interpreter on `main` (compiled): a fast filter and a cross-check of the mirror.
The kernel's `decide` in the proof term is the reference. -/
def nativeRun (p : LHL.Program) (n : Nat) (σ : LHL.State) (hs : List Int) : LHL.Interp.Res :=
  let body := match LHL.findProc p.procs p.main with | some q => q.body | none => .skip
  LHL.Interp.run n p.table body σ hs

def describe : LHL.Interp.Res → String
  | .done (.error k, _) => faultName k
  | .done (.ok _, _) => "ok"
  | .blocked => "blocked"
  | .outOfFuel => "oof"

def strLit (s : String) : String := (repr s).pretty

def intSrc (v : Int) : String := if v < 0 then s!"({v})" else toString v

def listSrc (l : List Int) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"

/-- `σ₀` as Lean source, exactly as `lh.refute.state` writes it. -/
def stateSrc (gs : List (String × Int)) (ars : List (String × List Int)) : String :=
  let g := gs.foldl (init := "fun _ => 0") fun acc (x, v) =>
    if v == 0 then acc else s!"LHL.upd ({acc}) {strLit x} ({v})"
  let a := ars.foldl (init := "fun _ => []") fun acc (x, v) =>
    if v.isEmpty then acc else s!"LHL.upd ({acc}) {strLit x} {listSrc v}"
  s!"⟨⟨{g}, {a}⟩, fun _ => 0⟩"

def entryText (gs : List (String × Int)) (ars : List (String × List Int)) : String :=
  if gs.isEmpty && ars.isEmpty then "(no inputs)" else
  ", ".intercalate (gs.map (fun (x, v) => s!"{x} = {v}") ++ ars.map (fun (x, v) => s!"{x} = {listSrc v}"))

/-- The domain as the failure message shows it: `{-3, …, 3} ∪ {extras}`. -/
def domText (dom : List Int) : String :=
  let base : List Int := [-3, -2, -1, 0, 1, 2, 3]
  let extra := (dom.filter (fun v => !base.contains v)).toArray.qsort (· < ·) |>.toList
  if extra.isEmpty then "{-3, …, 3}"
  else "{-3, …, 3} ∪ {" ++ ", ".intercalate (extra.map toString) ++ "}"

def secs (ms : Nat) : String :=
  let t := ms / 100
  s!"{t / 10}.{t % 10} s"

/-! ## Spec helpers -/

/-- The spec's namespace, and its definitions `pre`/`post` reach (the names `dsimp` unfolds). -/
def specInfo (s : Expr) : MetaM (String × List Name) := do
  match s.constName? with
  | none => return ("", [])
  | some n =>
    let pre := n.getPrefix
    let env ← getEnv
    let mut seen : NameSet := {}
    let mut todo : List Name := [n]
    let mut out : Array Name := #[]
    while !todo.isEmpty do
      let c := todo.head!
      todo := todo.tail!
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | continue
      let some v := ci.value? | continue
      unless ci matches .defnInfo _ do continue
      out := out.push c
      for d in v.getUsedConstants do
        if pre.isPrefixOf d && !seen.contains d && !d.isInternal then
          todo := d :: todo
    return (pre.toString, out.toList)

/-- Names of the scalars, locals and arrays the spec reads (`σ.gv x`, `σ.lv x`, `σ.arr a`). -/
partial def specReads (s : Expr) (unfold : List Name) : MetaM (List (String × String)) := do
  let env ← getEnv
  let mut acc : Array (String × String) := #[]
  let mut vals : Array Expr := #[s]
  for n in unfold do
    if let some v := (env.find? n).bind (·.value?) then vals := vals.push v
  for v in vals do
    let found := collect v
    for p in found do
      unless acc.contains p do acc := acc.push p
  return acc.toList
where
  collect (e : Expr) : List (String × String) :=
    let here : List (String × String) :=
      match e.getAppFn.constName?, e.getAppArgs with
      | some ``LHL.State.gv, #[_, n] => (strOf n).map (fun x => [("gv", x)]) |>.getD []
      | some ``LHL.State.lv, #[_, n] => (strOf n).map (fun x => [("lv", x)]) |>.getD []
      | some ``LHL.State.arr, #[_, n] => (strOf n).map (fun x => [("arr", x)]) |>.getD []
      | _, _ => []
    match e with
    | .app f a => here ++ collect f ++ collect a
    | .lam _ t b _ => collect t ++ collect b
    | .forallE _ t b _ => collect t ++ collect b
    | .letE _ t v b _ => collect t ++ collect v ++ collect b
    | .mdata _ b => collect b
    | .proj _ _ b => collect b
    | _ => here
  strOf (n : Expr) : Option String :=
    match n with
    | .lit (.strVal s) => some s
    | .app (.const _ _) (.lit (.strVal s)) => some s
    | _ => none

/-- Run a tactic (given as source) on a fresh goal of type `ty`; the closed proof, or `none`. -/
def proveBy (ty : Expr) (tac : String) : TacticM (Option Expr) := do
  let st ← saveState
  try
    let stx ← match Parser.runParserCategory (← getEnv) `tactic tac with
      | .ok s => pure s
      | .error _ => return none
    let mv ← mkFreshExprMVar ty
    let gs ← Term.withoutErrToSorry <| withoutRecover <| Tactic.run mv.mvarId! (evalTactic stx)
    if gs.isEmpty then
      let e ← instantiateMVars mv
      if e.hasMVar then st.restore; return none
      return some e
    else
      st.restore; return none
  catch _ =>
    st.restore; return none

/-- Elaborate `src` against `ty`; does it check without errors? -/
def elabChecks (src : String) : TacticM Bool := do
  let st ← saveState
  let ok ← withoutModifyingEnv do
    try
      let stx ← match Parser.runParserCategory (← getEnv) `term src with
        | .ok s => pure s
        | .error _ => return false
      let e ← Term.withoutErrToSorry do
        let e ← Term.elabTerm stx none
        Term.synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      return !e.hasMVar && !e.hasSyntheticSorry
    catch _ => return false
  st.restore
  return ok

/-! ## The driver -/

/-- `using tac`: the tactic's source, laid out for `(by …)`. -/
def tacticBlock (stx : Syntax) : String :=
  let raw := stx.reprint.getD (toString stx)
  let trimR (l : String) : List Char := (l.toList.reverse.dropWhile Char.isWhitespace).reverse
  let lines := (raw.splitOn "\n").map trimR |>.filter (!·.isEmpty)
  let lead (l : List Char) : Nat := (l.takeWhile (· == ' ')).length
  -- the first line follows `using` on its line, so its indentation is not the block's
  let ind := lines.tail.foldl (init := 1000) fun m l => min m (lead l)
  let body := match lines with
    | [] => []
    | l :: ls => ("  " ++ String.mk (l.drop (lead l))) :: ls.map (fun l => "  " ++ String.mk (l.drop ind))
  "(by\n" ++ "\n".intercalate body ++ ")"

-- @tg: implements:: [[openspec:lh-refute#Kernel replay is the reference]]
-- @tg: implements:: [[openspec:lh-refute#Honest failure reports]]
/-- The report of a run the mirror and LHL's interpreter see differently. -/
def disagreementText (prog : String) (r : Run) (kernel : String) (fuel : Nat) : String :=
  let elpiSays := if r.o.startsWith "fault:" then r.o.drop 6 else r.o
  s!"lh_refute: mirror disagreement: ELPI says {elpiSays}, kernel run says {kernel} ({prog}" ++
    (if r.g.isEmpty && r.a.isEmpty then "" else s!", entry {entryText r.g r.a}") ++
    s!", oracle {listSrc r.hs}, fuel {fuel})" ++
    "\n  next:     add the case to tests/Differential.lean, then fix the clause" ++
    "\n  doc:      tg.md/architecture/refutations.md#Reading a failed search"

structure Found where
  run : Run
  tier : Tier
  native : LHL.Interp.Res

-- @tg: implements:: [[openspec:lh-refute#Refutation through the verified interpreter]]
-- @tg: implements:: [[openspec:lh-refute#Postcondition witness]]
-- @tg: implements:: [[openspec:lh-refute#Refutations stay in every arm's scope]]
-- @tg: implements:: [[openspec:lh-refute#Honest failure reports]]
-- @tg: implements:: [[openspec:lh-refute#Precondition filtering]]
/-- The driver: read the search stream, decide, cross-check, build and check the term. -/
unsafe def refuteCore (prog : Elpi.ProgramRef) (opts : Opts) (usingTac : Option Syntax)
    (printTerm : Bool) : TacticM Unit := do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let fail (m : MessageData) : TacticM Unit := throwError m
  let some h := tgt.not? | throwError "lh_refute: the goal is not ¬ LHL.Holds S P: {tgt}"
  unless h.isAppOfArity ``LHL.Holds 2 do
    throwError "lh_refute: the goal is not ¬ LHL.Holds S P: {tgt}"
  let s := h.getArg! 0
  let p := h.getArg! 1
  let some pName := p.constName?
    | throwError "lh_refute: the program must be a named constant: {p}"
  let pShort := pName.getString!
  let (prefix_, helpers) ← specInfo s
  let specSrc ← match s.constName? with
    | some n => pure n.toString
    | none => do
      let f ← withOptions (fun o => o.setBool `pp.fullNames true) (ppExpr s)
      pure s!"({f})"
  let unfold := helpers.map toString
  let unfoldSrc := ", ".intercalate unfold
  let unfoldPre := if unfold.isEmpty then "" else unfoldSrc ++ ", "
  let goalSrc := s!"¬ LHL.Holds {specSrc} {pName}"
  let t0 ← IO.monoMsNow
  let progVal ← evalExpr LHL.Program (mkConst ``LHL.Program) p
  -- Lean deciders (compiled): `pre` when ELPI cannot read it, and tier 1 `post`.
  let stTy := mkConst ``LHL.State
  let exTy := mkConst ``LHL.Exit
  let dsimpTac := if unfold.isEmpty then "dsimp only" else s!"dsimp only [{unfoldSrc}]"
  let preInstTy ← withLocalDeclD `σ stTy fun σ => do
    mkForallFVars #[σ] (mkApp (mkConst ``Decidable) (mkApp2 (mkConst ``LHL.Spec.pre) s σ))
  let postInstTy ← withLocalDeclD `σ stTy fun σ => withLocalDeclD `e exTy fun e => do
    mkForallFVars #[σ, e] (mkApp (mkConst ``Decidable)
      (mkNot (mkApp3 (mkConst ``LHL.Spec.post) s σ e)))
  let instTac (vars : String) :=
    s!"(intro {vars}; first | ({dsimpTac}; infer_instance) | infer_instance)"
  let preDec? ← do
    match ← proveBy preInstTy (instTac "σ") with
    | none => pure none
    | some inst =>
      let f ← withLocalDeclD `σ stTy fun σ => do
        mkLambdaFVars #[σ] (mkApp2 (mkConst ``Decidable.decide)
          (mkApp2 (mkConst ``LHL.Spec.pre) s σ) (mkApp inst σ))
      pure (some (← evalExpr (LHL.State → Bool) (← mkArrow stTy (mkConst ``Bool)) f))
  let postDec? ← do
    match ← proveBy postInstTy (instTac "σ e") with
    | none => pure none
    | some inst =>
      let f ← withLocalDeclD `σ stTy fun σ => withLocalDeclD `e exTy fun e => do
        mkLambdaFVars #[σ, e] (mkApp2 (mkConst ``Decidable.decide)
          (mkNot (mkApp3 (mkConst ``LHL.Spec.post) s σ e)) (mkApp2 inst σ e))
      pure (some (← evalExpr (LHL.State → LHL.Exit → Bool)
        (← mkArrow stTy (← mkArrow exTy (mkConst ``Bool))) f))
  let reads ← specReads s helpers
  -- The search stream, with the spec available to ELPI under an auxiliary name.
  let auxName := `LambdaHoare.Refute.auxSpec
  let (hdr, stats, found?, stop, firstUnknown?) ← withoutModifyingEnv do
    let specTy := mkConst ``LHL.Spec
    addDecl (Declaration.defnDecl
      (mkDefinitionValEx auxName [] specTy s ReducibilityHints.abbrev DefinitionSafety.safe []))
    let q := s!"lh.search.go \{\{{pName}}} " ++
      s!"\{\{fun (σ : LHL.State) => LHL.Spec.pre {auxName} σ}} {strLit prefix_} " ++
      s!"\{\{{auxName}}} {opts.fuel} Out"
    let sols ← Elpi.query prog q searchSteps
    let mut cur := sols
    let mut hdr : Header := default
    let mut stats : Stats := {}
    let mut found? : Option Found := none
    let mut stop := Stop.streamEnd
    let mut firstUnknown? : Option (Run × LHL.Exit × String × String) := none
    let mut preCache : Std.HashMap String Bool := {}
    repeat
      match cur with
      | .nil => stop := .streamEnd; break
      | .cons (.error e) _ => throwError "lh_refute: the search failed in ELPI: {e}"
      | .cons (.ok sol) tl =>
        cur := tl.get
        let some out := (sol.get? "Out" : Option String) | throwError "lh_refute: no output"
        let j ← match Json.parse out with
          | .ok j => pure j
          | .error e => throwError "lh_refute: bad search output {out}: {e}"
        let t := (j.getObjValAs? String "t").toOption.getD ""
        if t == "hdr" then
          hdr ← match fromJson? j with
            | .ok h => pure h
            | .error e => throwError "lh_refute: bad header {out}: {e}"
          if hdr.pre == "lean" && preDec?.isNone then
            let pre ← withLocalDeclD `σ stTy fun σ => do
              let ty ← whnfD (mkApp2 (mkConst ``LHL.Spec.pre) s σ)
              let f ← withOptions (fun o => o.setBool `pp.fieldNotation true) (ppExpr ty)
              pure (toString f)
            let pre := pre.replace "{ name := " "" |>.replace "\" }" "\""
            throwError "lh_refute: precondition is not decidable (no ELPI reflection, no Decidable instance): {pre}"
          continue
        let now ← IO.monoMsNow
        if t == "lvl" then
          stats := { stats with level := (j.getObjValAs? Nat "k").toOption.getD stats.level }
          if now - t0 > opts.timeout * 1000 then stop := .timeout; break
          continue
        if t == "end" then stop := .exhausted; break
        let r : Run ← match fromJson? j with
          | .ok r => pure r
          | .error e => throwError "lh_refute: bad candidate {out}: {e}"
        if t == "pre" then
          stats := { stats with preElpi := stats.preElpi + 1 }
          continue
        stats := { stats with runs := stats.runs + 1, fuelMax := max stats.fuelMax r.f }
        let σ₀ := mkState r.g r.a
        let preOk ← if hdr.pre == "elpi" then pure true else do
          let key := toString (toJson (r.g, r.a))
          match preCache.get? key with
          | some b => pure b
          | none =>
            let b := (preDec?.getD fun _ => true) σ₀
            preCache := preCache.insert key b
            pure b
        if r.o == "blocked" then stats := { stats with blocked := stats.blocked + 1 }
        else if r.o == "oof" then stats := { stats with oof := stats.oof + 1 }
        else if !preOk then stats := { stats with preLean := stats.preLean + 1 }
        else
          let nat := nativeRun progVal r.f σ₀ r.hs
          -- LHL's interpreter (the function the kernel's `decide` evaluates) decides: a run the
          -- mirror reports differently is a clause bug, reported and never turned into a claim.
          let elpiSays := if r.o.startsWith "fault:" then r.o.drop 6 else r.o
          if describe nat != elpiSays then
            throwError (disagreementText pShort r (describe nat) r.f)
          if r.o.startsWith "fault:" then
            found? := some ⟨r, .fault, nat⟩; break
          else
            match nat with
            | .done (.ok e, _) =>
              match postDec? with
              | some dec =>
                if dec σ₀ e then found? := some ⟨r, .dec, nat⟩; break
              | none =>
                let sig := stateSrc r.g r.a
                let obs := reads.filterMap fun (kind, x) =>
                  match kind with
                  | "lv" => some s!"(LHL.Exit.state e).lv {strLit x} = {intSrc (e.state.loc ⟨x⟩)}"
                  | "gv" => some s!"(LHL.Exit.state e).gv {strLit x} = {intSrc (e.state.glob.vars ⟨x⟩)}"
                  | _ => some s!"(LHL.Exit.state e).arr {strLit x} = {listSrc (e.state.glob.arrs ⟨x⟩)}"
                let bad := if obs.isEmpty then "fun _ => true"
                  else s!"fun e => decide ({" ∧ ".intercalate obs})"
                let hbadTy := s!"∀ e, ({bad}) e = true → ¬ LHL.Spec.post {specSrc} {sig} e"
                let auto := "(fun e hb hpost => by simp only [decide_eq_true_eq] at hb; " ++
                  "simp_all [" ++ unfoldPre ++ "LHL.State.lv, LHL.State.gv, " ++
                  "LHL.State.arr, LHL.upd] <;> first | omega | decide)"
                if ← elabChecks s!"({auto} : {hbadTy})" then
                  found? := some ⟨r, .obs 2 bad auto, nat⟩; break
                match usingTac with
                | some tac =>
                  let blk := tacticBlock tac
                  if ← elabChecks s!"({blk} : {hbadTy})" then
                    found? := some ⟨r, .obs 3 bad blk, nat⟩; break
                | none =>
                  -- keep searching: a later candidate may be witnessed by tier 1 or 2
                  if firstUnknown?.isNone then firstUnknown? := some (r, e, bad, hbadTy)
            | _ => pure ()  -- unreachable: `describe nat` agreed with "ok"
        if (← IO.monoMsNow) - t0 > opts.timeout * 1000 then stop := .timeout; break
    return (hdr, stats, found?, stop, firstUnknown?)
  let searchMs := (← IO.monoMsNow) - t0
  let lens := if hdr.arrays.isEmpty then "no arrays" else "array lengths 0..4 where not fixed"
  let domLine := s!"ints {domText hdr.dom}; " ++ lens
  let searched := s!"{stats.runs + stats.preElpi} candidates up to |·| = {stats.level} " ++
    s!"({stats.preElpi} filtered by pre (elpi), {stats.preLean} filtered by pre (lean), " ++
    s!"{stats.blocked} blocked by assume, {stats.oof} out of fuel), fuel ≤ {max stats.fuelMax (hdr.sched.getLast?.getD opts.fuel)}, {secs searchMs}"
  let trailer := "\n  doc:      tg.md/architecture/refutations.md#Reading a failed search" ++
    "\nThis does not mean the program is correct."
  if opts.trace then
    let preBy := if hdr.pre == "elpi" then "ELPI" else "Lean"
    logInfo m!"lh_refute: domain {domText hdr.dom}\n  harvested from the program: {hdr.pc}\n  harvested from the spec: {hdr.sc}\n  BitVec widths: {hdr.ws}\n  pre: decided in {preBy}"
  if let (none, some (r, e, bad, hbadTy)) := (found?, firstUnknown?) then
    let exitVals := ", ".intercalate (reads.filterMap fun (kind, x) =>
      if kind == "lv" then some s!"{x} = {e.state.loc ⟨x⟩}" else none)
    throwError ("lh_refute: postcondition witness needs a proof (tier 3)\n" ++
      s!"  goal:     {goalSrc}\n" ++
      "  reason:   the postcondition has no Decidable instance, and simp/omega (tier 2) could not refute it\n" ++
      s!"  first undecided candidate: entry {entryText r.g r.a}, oracle {listSrc r.hs}, exit {exitVals}\n" ++
      s!"  bad:      {bad}\n" ++
      s!"  open:     {hbadTy}\n" ++
      "  next:     `lh_refute using tac` tries tac on each candidate in order" ++ trailer)
  let some fd := found? | do
    let head := match stop with
      | .timeout => s!"lh_refute: timeout after {opts.timeout} s"
      | _ => "lh_refute: no counterexample found"
    let bigLine := if hdr.big.isEmpty then "" else
      "\n  arrays:   " ++ ", ".intercalate (hdr.big.map fun (x, n) => s!"{x} has {n} cells") ++
        ", more than the 1024 the search builds: no candidate was run"
    throwError (head ++
      "\n  rule:     search (decisions#Refutation search with harvested constants)" ++ bigLine ++
      s!"\n  goal:     {goalSrc}" ++
      s!"\n  domain:   {domLine}" ++
      s!"\n  searched: {searched}" ++
      s!"\n  limits:   fuel ≤ {opts.fuel}, timeout {opts.timeout} s" ++ trailer)
  -- The emitted fuel: the first schedule level at which LHL's run completes.
  let σ₀ := mkState fd.run.g fd.run.a
  let n := (hdr.sched.filter (· ≤ fd.run.f)).find? (fun f =>
      match nativeRun progVal f σ₀ fd.run.hs with
      | .done _ => true
      | _ => false) |>.getD fd.run.f
  let (wk, wb, wh) := match fd.tier with
    | .fault => ("fault", "", "")
    | .dec => ("dec", "", "")
    | .obs _ b h => ("obs", b, h)
  let pairs {α} (f : α → String) (l : List (String × α)) : String :=
    "[" ++ ", ".intercalate (l.map fun (x, v) => s!"({strLit x}, {f v})") ++ "]"
  -- the program's definitions in its namespace, for the entry-state proof's `simp`
  let (_, progDefs) ← specInfo p
  let progUnfold := ", ".intercalate (progDefs.map toString)
  let q := s!"lh.refute.q \{\{({strLit progUnfold} : String)}} \{\{({strLit specSrc} : String)}} " ++
    s!"\{\{({unfold.map strLit} : List String)}} \{\{({hdr.arrays.map strLit} : List String)}} " ++
    s!"\{\{({pairs intSrc fd.run.g} : List (String × Int))}} " ++
    s!"\{\{({pairs listSrc fd.run.a} : List (String × List Int))}} " ++
    s!"\{\{({listSrc fd.run.hs} : List Int)}} {n} " ++
    s!"\{\{({strLit wk} : String)}} \{\{({strLit wb} : String)}} \{\{({strLit wh} : String)}} " ++
    s!"\{\{{goalSrc}}} T Src"
  let hb0 ← IO.getNumHeartbeats
  let k0 ← IO.monoMsNow
  let sols ← Elpi.query prog q searchSteps
  let elpiSays := if fd.run.o.startsWith "fault:" then fd.run.o.drop 6 else fd.run.o
  let disagreement := disagreementText pShort fd.run (describe (nativeRun progVal n σ₀ fd.run.hs)) n
  let (prf, src) ← match sols.head? with
    | some (.ok sol) =>
      match (sol.get? "T" : Option Expr), (sol.get? "Src" : Option String) with
      | some t, some src => pure (t, src)
      | _, _ => throwError "lh_refute: no proof term"
    | some (.error e) =>
      if describe fd.native != elpiSays then throwError disagreement
      throwError "lh_refute: {e}"
    | none => throwError "lh_refute: no clause builds the term"
  unless ← isDefEq (← inferType prf) tgt do throwError disagreement
  -- ELPI checked the term in its own copy of the environment; auxiliary definitions made there
  -- (matchers) do not exist here, so the checked source is elaborated again in this context.
  let stx ← match Parser.runParserCategory (← getEnv) `term src with
    | .ok s => pure s
    | .error e => throwError "lh_refute: cannot parse the built term: {e}"
  let prf ← Term.withoutErrToSorry do
    let e ← Term.elabTermEnsuringType stx tgt
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  goal.assign prf
  replaceMainGoal []
  let kernelMs := (← IO.monoMsNow) - k0
  let hb := ((← IO.getNumHeartbeats) - hb0) / 1000
  let absTotal := (fd.run.g.map (·.2.natAbs)).sum + ((fd.run.a.map (·.2)).flatten.map Int.natAbs).sum +
    (fd.run.hs.map Int.natAbs).sum
  if opts.trace then
    let res : Json := Json.mkObj [
      ("program", toJson pName.toString), ("entry", toJson (fd.run.g, fd.run.a)),
      ("oracle", toJson fd.run.hs), ("abs", toJson absTotal), ("fuel", toJson n),
      ("tier", toJson fd.tier.num), ("outcome", toJson elpiSays),
      ("candidates", toJson (stats.runs + stats.preElpi)), ("filtered_pre", toJson (stats.preElpi + stats.preLean)),
      ("search_ms", toJson searchMs), ("kernel_ms", toJson kernelMs), ("heartbeats_k", toJson hb)]
    logInfo m!"lh_refute: counterexample entry {entryText fd.run.g fd.run.a}, oracle {listSrc fd.run.hs}, fuel {n}, witness tier {fd.tier.num}\nlh_refute result: {res.compress}"
  if printTerm then
    logInfo m!"lh_refute? proof term:\n{src}"
  let _ := fail

syntax lhRefOpt := " (" ident " := " term ")"
syntax (name := lhRefute) "lh_refute" lhRefOpt* (" using " tacticSeq)? : tactic
syntax (name := lhRefuteQ) "lh_refute?" lhRefOpt* (" using " tacticSeq)? : tactic
/-- `lh_refute_with prog …`: `lh_refute` with another ELPI program (tests load deliberately
wrong clauses this way). -/
syntax (name := lhRefuteWith) "lh_refute_with " ident lhRefOpt* : tactic

def parseOpts (os : Array Syntax) : TacticM Opts := do
  let mut o : Opts := {}
  for x in os do
    let key := x[1].getId.toString
    let v := x[3]
    match key with
    | "fuel" => o := { o with fuel := v.isNatLit?.getD o.fuel }
    | "timeout" => o := { o with timeout := v.isNatLit?.getD o.timeout }
    | "trace" => o := { o with trace := v.isOfKind ``Parser.Term.trueVal || v.getId == `true }
    | _ => throwErrorAt x[1] "lh_refute: unknown option {key} (expected fuel, timeout or trace)"
  return o

@[tactic lhRefute] unsafe def evalRefute : Tactic := fun stx => do
  let tac := if stx[2].getNumArgs > 0 then some stx[2][1] else none
  refuteCore lh_refute (← parseOpts stx[1].getArgs) tac false

@[tactic lhRefuteQ] unsafe def evalRefuteQ : Tactic := fun stx => do
  let tac := if stx[2].getNumArgs > 0 then some stx[2][1] else none
  refuteCore lh_refute (← parseOpts stx[1].getArgs) tac true

@[tactic lhRefuteWith] unsafe def evalRefuteWith : Tactic := fun stx => do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let prog ← evalConst Elpi.ProgramRef n
  refuteCore prog (← parseOpts stx[2].getArgs) none false

end LambdaHoare.Refute
