import LambdaHoare.Refute
import LambdaHoare.Conc.Common
import LHLConc.Refute
import LambdaHoare.Conc.Witness

/-!
# `lh_conc_refute`: concurrent refutations (M6)

`lh_conc_refute` closes `¬ LHL.Conc.CHolds s P`.

* ELPI (`elpi/lh_conc.elpi`, one clause per `CStep` constructor, and `elpi/lh_conc_search.elpi`)
  enumerates entry states in M2's minimal-first order.
* For each entry it runs a depth-first search over interleavings, raising the preemption bound
  `0, 1, …, preempt`. Local steps are not scheduling points, and a visited map cuts repeated
  configurations.
* Each execution the search finds becomes Lean source: a chain of `LHL.Conc.Reach.step`, one
  `refine` per step. The chain is the witness of `LHL.Conc.not_cholds_of_fault_mkCEntry` (the
  execution faults) or `not_cholds_of_post_mkCEntry` (it ends in a state whose postcondition
  Lean decides false).

The search is untrusted. The elaborator and the kernel check every step against
`concurrency/LHLConc/Semantics.lean`; a step they reject is a mirror bug and is reported as one.
A failed search is bounded. It never means the program is correct.
-/

namespace LambdaHoare.Conc

open Lean Meta Elab Tactic
open LambdaHoare.Conc.Common (mkState strLit intSrc listSrc domText secs specInfo proveBy searchSteps)

elpi_program lh_conc
elpi_accumulate lh_conc lp%{ accumulate lean. }%
elpi_accumulate lh_conc file "../../elpi/lh_ast.elpi"
elpi_accumulate lh_conc file "../../elpi/lh_reflect.elpi"
elpi_accumulate lh_conc file "../../elpi/lh_eval.elpi"
elpi_accumulate lh_conc file "../../elpi/lh_bigstep.elpi"
elpi_accumulate lh_conc file "../../elpi/lh_show.elpi"
elpi_accumulate lh_conc file "../../elpi/lh_reify.elpi"
elpi_accumulate lh_conc file "../../elpi/lh_conc_dom.elpi"
elpi_accumulate lh_conc file "../../elpi/lh_conc.elpi"
elpi_accumulate lh_conc file "../../elpi/lh_conc_search.elpi"

/-- A bounded quantifier over the integers `0 ≤ j < n` is decided over `j < n.toNat`, so that
    preconditions such as `OnTheFlyGC.pre` are decidable by `decide`. -/
instance decIntBall (n : Int) (P : Int → Prop) [DecidablePred P] :
    Decidable (∀ j : Int, 0 ≤ j → j < n → P j) :=
  decidable_of_iff (∀ k : Nat, k < n.toNat → P k) ⟨
    fun h j h0 h1 => by
      have := h j.toNat (by omega)
      rwa [Int.toNat_of_nonneg h0] at this,
    fun h k hk => h k (by omega) (by omega)⟩

/-- `specInfo`'s helpers plus the `LHL.*` definitions they reach that return a `Prop` or an
    `LHL.Assn` (benchmark vocabulary such as `QuickSortRec.LenIs` and `Sorted`, which live outside
    the spec's namespace), so that `pre` and `post` unfold to decidable connectives. -/
def specHelpers (s : Expr) : MetaM (String × List Name) := do
  let (pre, hs) ← specInfo s
  let env ← getEnv
  let isPropDef (c : Name) : MetaM Bool := do
    let some ci := env.find? c | return false
    unless ci matches .defnInfo _ do return false
    unless (`LHL).isPrefixOf c do return false
    forallTelescopeReducing ci.type fun _ r => do
      return r.isSort || r.isConstOf ``LHL.Assn
  let mut seen : NameSet := hs.foldl (·.insert ·) {}
  let mut todo := hs
  let mut out := hs.toArray
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    let some v := (env.find? c).bind (·.value?) | continue
    for d in v.getUsedConstants do
      if !seen.contains d && !d.isInternal && (← isPropDef d) then
        seen := seen.insert d
        out := out.push d
        todo := d :: todo
  return (pre, out.toList)

structure Opts where
  /-- Most steps of one execution. -/
  fuel : Nat := 400
  /-- Highest preemption bound tried. -/
  preempt : Nat := 3
  /-- Havoc values: the first `havoc` values of the domain. -/
  havoc : Nat := 5
  /-- Most configurations one search (one entry, one bound) expands. -/
  budget : Nat := 200000
  /-- Shared steps a thread without `assert` runs between switches for free; running on costs a
      preemption, yielding at the end costs none (0: no segments). -/
  segment : Nat := 1
  /-- Wall-clock limit in seconds, checked between entries and between results. -/
  timeout : Nat := 60
  /-- Largest total absolute value of an entry state (M2's levels `0 … 5`). -/
  level : Nat := 5
  deriving Inhabited

structure Header where
  dom : List Int
  havoc : List Int
  deriving FromJson, Inhabited

structure Fin where
  g : List (String × Int)
  a : List (String × List Int)
  l : List (String × Int)
  deriving FromJson, Inhabited

/-- One complete execution: entry, preemption bound, outcome, steps, final state, proof lines. -/
structure Run where
  g : List (String × Int)
  a : List (String × List Int)
  k : Nat
  o : String
  n : Nat
  fin : Option Fin := none
  lines : List String
  deriving FromJson, Inhabited

structure Stat where
  g : List (String × Int)
  a : List (String × List Int)
  k : Nat
  n : Nat
  st : Nat
  deriving FromJson, Inhabited

/-- The final state of an execution, as a value. -/
def finState (f : Fin) : LHL.State :=
  { glob := { vars := fun x => (f.g.lookup x.name).getD 0, arrs := fun a => (f.a.lookup a.name).getD [] },
    loc := fun x => (f.l.lookup x.name).getD 0 }

/-- An integer as an ELPI query term: the query parser reads no negative literal. -/
def elpiInt (v : Int) : String := if v < 0 then s!"(0 - {-v})" else toString v

/-- An entry state as ELPI lists: names, then values (`["x"] [1]`, `["a"] [[1, (0 - 2)]]`). -/
def elpiGs (gs : List (String × Int)) : String :=
  "[" ++ ", ".intercalate (gs.map fun (x, _) => strLit x) ++ "] [" ++
    ", ".intercalate (gs.map fun (_, v) => elpiInt v) ++ "]"
def elpiAs (ars : List (String × List Int)) : String :=
  "[" ++ ", ".intercalate (ars.map fun (x, _) => strLit x) ++ "] [" ++
    ", ".intercalate (ars.map fun (_, v) => "[" ++ ", ".intercalate (v.map elpiInt) ++ "]") ++ "]"

/-- `gv` and `contents` of `mkCEntry` as Lean source. -/
def gvSrc (gs : List (String × Int)) : String :=
  gs.foldl (init := "(fun _ => (0 : Int))") fun acc (x, v) =>
    if v == 0 then acc else s!"(LHL.upd {acc} (LHL.GVar.mk {strLit x}) {intSrc v})"

def contentsSrc (ars : List (String × List Int)) : String :=
  ars.foldl (init := "(fun _ => ([] : List Int))") fun acc (x, v) =>
    if v.isEmpty then acc else s!"(LHL.upd {acc} (LHL.GAVar.mk {strLit x}) ({listSrc v} : List Int))"

def entryText (gs : List (String × Int)) (ars : List (String × List Int)) : String :=
  if gs.isEmpty && ars.isEmpty then "all zero" else
  ", ".intercalate (gs.map (fun (x, v) => s!"{x} = {v}") ++ ars.map (fun (x, v) => s!"{x} = {listSrc v}"))

/-- The schedule of an execution: which thread each step belongs to, from the proof lines. -/
def scheduleText (lines : List String) : String :=
  let who (l : String) : String :=
    let l := (l.splitOn "LHL.Conc.CStep.").drop 1
    let path := l.takeWhile (fun s => s.startsWith "parLeft" || s.startsWith "parRight")
    let leaf := (l.getLast?.getD "").takeWhile (fun c => c.isAlphanum || c == '_')
    String.join (path.map fun s => if s.startsWith "parLeft" then "L" else "R") ++
      (if path.isEmpty then "" else ".") ++ leaf.toString
  " ".intercalate ((lines.filter (·.startsWith "refine LHL.Conc.Reach.step") ++
    lines.filter (·.startsWith "exact LHL.Conc.Reach.fault")).map who)

/-- Elaborate `src` against `ty`, or return the first error. -/
def elabAgainst (src : String) (ty : Expr) : TacticM (Except String Expr) := do
  let st ← saveState
  try
    let stx ← match Parser.runParserCategory (← getEnv) `term src with
      | .ok s => pure s
      | .error e => return .error s!"parse: {e}"
    -- a long execution is a deep term: its tactic script nests one block per step
    let e ← withTheReader Core.Context ({ · with maxRecDepth := 100000 }) <| Term.withoutErrToSorry do
      let e ← Term.elabTermEnsuringType stx ty
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    if e.hasMVar || e.hasSyntheticSorry then
      -- an error inside a `by` block is logged and leaves a `sorry`: report the first one
      let errs := (← Core.getMessageLog).toList.filter (·.severity == .error)
      let first ← match errs.head? with
        | some m => m.data.toString
        | none => pure "the term has holes"
      st.restore
      return .error first
    return .ok e
  catch ex =>
    let m ← ex.toMessageData.toString
    st.restore
    return .error m

-- @tg: implements:: [[openspec:lh-conc#Concurrent refutation]]
-- @tg: implements:: [[openspec:lh-conc#Bounded interleaving search]]
/-- The driver: read the search stream, decide `pre` and `post` in Lean, build and check the
    `Reach` witness. -/
unsafe def refuteCore (opts : Opts) (replay? : Option String := none) : TacticM Unit := do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some h := tgt.not? | throwError "lh_conc_refute: the goal is not ¬ LHL.Conc.CHolds s P: {tgt}"
  unless h.isAppOfArity ``LHL.Conc.CHolds 2 do
    throwError "lh_conc_refute: the goal is not ¬ LHL.Conc.CHolds s P: {tgt}"
  let s := h.getArg! 0
  let p := h.getArg! 1
  let some pName := p.constName?
    | throwError "lh_conc_refute: the program must be a named constant: {p}"
  let (prefix_, helpers) ← specHelpers s
  let unfold := helpers.map toString
  let unfoldSrc := ", ".intercalate unfold
  let dsimpTac := if unfold.isEmpty then "skip" else s!"dsimp only [{unfoldSrc}]"
  let simpTac := if unfold.isEmpty then "skip" else s!"simp only [{unfoldSrc}]"
  -- After a long execution the final state is a deep term: the elaborator's `decide` and `dsimp`
  -- reach `maxRecDepth`, a runtime error `first` does not catch. So the first alternatives unfold
  -- under a higher limit and let the kernel evaluate the instance (`decide +kernel`: a kernel
  -- check, no extra axiom); the elaborator's `decide` remains as a fallback.
  let deep := "set_option maxRecDepth 100000 in"
  let decideTac := s!"first | ({deep} decide +kernel) | ({deep} ({dsimpTac} <;> decide +kernel)) | " ++
    s!"decide | ({dsimpTac} <;> decide) | ({simpTac} <;> decide)"
  let stTy := mkConst ``LHL.State
  -- `pre` must be decidable: refused before any search otherwise.
  let preInstTy ← withLocalDeclD `σ stTy fun σ => do
    mkForallFVars #[σ] (mkApp (mkConst ``Decidable) (mkApp2 (mkConst ``LHL.Conc.CSpec.pre) s σ))
  let instTac (vars : String) :=
    s!"(intro {vars}; first | ({dsimpTac}; infer_instance) | infer_instance)"
  let some preInst ← proveBy preInstTy (instTac "σ") | do
    let pre ← withLocalDeclD `σ stTy fun σ => do
      let ty ← whnfD (mkApp2 (mkConst ``LHL.Conc.CSpec.pre) s σ)
      pure (toString (← ppExpr ty))
    throwError ("lh_conc_refute: precondition is not decidable: no Decidable instance for\n  " ++
      s!"pre:  {pre}\n  no search was run (docs/lh/conc-opsem.md#preconditions)")
  let preF ← withLocalDeclD `σ stTy fun σ => do
    mkLambdaFVars #[σ] (mkApp2 (mkConst ``Decidable.decide)
      (mkApp2 (mkConst ``LHL.Conc.CSpec.pre) s σ) (mkApp preInst σ))
  let preDec ← evalExpr (LHL.State → Bool) (← mkArrow stTy (mkConst ``Bool)) preF
  let postInstTy ← withLocalDeclD `σ stTy fun σ => withLocalDeclD `τ stTy fun τ => do
    mkForallFVars #[σ, τ] (mkApp (mkConst ``Decidable)
      (mkNot (mkApp3 (mkConst ``LHL.Conc.CSpec.post) s σ τ)))
  let postDec? ← do
    match ← proveBy postInstTy (instTac "σ τ") with
    | none => pure none
    | some inst =>
      let f ← withLocalDeclD `σ stTy fun σ => withLocalDeclD `τ stTy fun τ => do
        mkLambdaFVars #[σ, τ] (mkApp2 (mkConst ``Decidable.decide)
          (mkNot (mkApp3 (mkConst ``LHL.Conc.CSpec.post) s σ τ)) (mkApp2 inst σ τ))
      pure (some (← evalExpr (LHL.State → LHL.State → Bool)
        (← mkArrow stTy (← mkArrow stTy (mkConst ``Bool))) f))
  let t0 ← IO.monoMsNow
  let auxName := `LambdaHoare.Conc.auxSpec
  -- The search is bounded by `timeout`, not by heartbeats: the limit is lifted for it alone.
  let (hdr, found?, stats, timedOut) ← withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <|
    withoutModifyingEnv do
    addDecl (Declaration.defnDecl
      (mkDefinitionValEx auxName [] (mkConst ``LHL.Conc.CSpec) s ReducibilityHints.abbrev
        DefinitionSafety.safe []))
    let P := s!"\{\{{pName}}} \{\{{auxName}}} {strLit prefix_}"
    let toJson? (s : Except Elpi.ElpiError Elpi.Solution) : TacticM Json := do
      match s with
      | .error e => throwError "lh_conc_refute: the search failed in ELPI: {e}"
      | .ok sol =>
        let some out := (sol.get? "Out" : Option String) | throwError "lh_conc_refute: no output"
        match Json.parse out with
        | .ok j => pure j
        | .error e => throwError "lh_conc_refute: bad search output {out}: {e}"
    let first (q : String) : TacticM Json := do
      match ← Elpi.query lh_conc q searchSteps with
      | .cons s _ => toJson? s
      | .nil => throwError "lh_conc_refute: the search failed in ELPI: {q} has no solution"
    -- A given witness: no search; its entry must satisfy `pre`, and it must end in a fault or
    -- outside `post`.
    if let some q := replay? then
      let r : Run ← match fromJson? (← first q) with
        | .ok r => pure r
        | .error e => throwError "lh_conc_refute: bad execution: {e}"
      unless preDec (mkState r.g r.a) do
        throwError "lh_conc_refute: the given entry state does not satisfy pre\n  entry:    {entryText r.g r.a}"
      if r.o.startsWith "fault:" then
        return (default, some (r, true), (1, 0, 0, 0, 1), false)
      match postDec?, r.fin with
      | some dec, some f =>
        unless dec (mkState r.g r.a) (finState f) do
          throwError ("lh_conc_refute: the given execution ends without a fault and inside post" ++
            s!"\n  entry:    {entryText r.g r.a}\n  outcome:  {r.o} after {r.n} steps")
        return (default, some (r, false), (1, 0, 0, 0, 1), false)
      | none, _ => throwError "lh_conc_refute: the given execution ends without a fault, and post is not decidable"
      | _, none => throwError "lh_conc_refute: the given execution has no final state"
    let hdr : Header ← match fromJson? (← first s!"lh.conc.hdr {P} {opts.havoc} Out") with
      | .ok h => pure h
      | .error e => throwError "lh_conc_refute: bad header: {e}"
    let mut found? : Option (Run × Bool) := none
    -- entries searched, configurations expanded, budget hits, entries filtered by pre, executions
    let mut stats : Nat × Nat × Nat × Nat × Nat := (0, 0, 0, 0, 0)
    let mut timedOut := false
    -- Entry states level by level, smallest first; `pre` filters them before any search.
    for lvl in List.range (opts.level + 1) do
      if found?.isSome || timedOut then break
      let mut ents ← Elpi.query lh_conc s!"lh.conc.entry.at {P} {lvl} Out" searchSteps
      repeat
        match ents with
        | .nil => break
        | .cons s tl =>
          let j ← toJson? s
          ents := tl.get
          if (← IO.monoMsNow) - t0 > opts.timeout * 1000 then timedOut := true; break
          let g : List (String × Int) := (j.getObjValAs? _ "g").toOption.getD []
          let a : List (String × List Int) := (j.getObjValAs? _ "a").toOption.getD []
          unless preDec (mkState g a) do
            let (e, c, bh, pf, x) := stats
            stats := (e, c, bh, pf + 1, x)
            continue
          -- the search stops itself at the deadline (stop 3): a single entry may not overrun it
          let left := (opts.timeout * 1000 - ((← IO.monoMsNow) - t0)) / 1000 + 1
          let q := s!"lh.conc.search1 {P} {opts.fuel} {opts.preempt} {opts.havoc} {opts.budget} " ++
            s!"{opts.segment} {left} {elpiGs g} {elpiAs a} Out"
          let mut res ← Elpi.query lh_conc q searchSteps
          repeat
            match res with
            | .nil => break
            | .cons s tl =>
              let j ← toJson? s
              res := tl.get
              if (j.getObjValAs? String "t").toOption == some "stat" then
                let st : Stat ← match fromJson? j with
                  | .ok s => pure s
                  | .error e => throwError "lh_conc_refute: bad statistics {j}: {e}"
                let (e, c, bh, pf, x) := stats
                stats := (if st.k == 0 then e + 1 else e, c + st.n, if st.st == 2 then bh + 1 else bh, pf, x)
                if st.st == 3 then timedOut := true; break
                continue
              if (← IO.monoMsNow) - t0 > opts.timeout * 1000 then timedOut := true; break
              let r : Run ← match fromJson? j with
                | .ok r => pure r
                | .error e => throwError "lh_conc_refute: bad execution {j}: {e}"
              let (e, c, bh, pf, x) := stats
              stats := (e, c, bh, pf, x + 1)
              if r.o.startsWith "fault:" then
                found? := some (r, true); break
              match postDec?, r.fin with
              | some dec, some f =>
                if dec (mkState r.g r.a) (finState f) then found? := some (r, false); break
              | _, _ => pure ()
          if found?.isSome || timedOut then break
    return (hdr, found?, stats, timedOut)
  let ms := (← IO.monoMsNow) - t0
  let (entries, confs, budgetHits, preFiltered, execs) := stats
  let trailer := "\n  doc:      docs/lh/conc-opsem.md#reading-a-failed-search" ++
    "\nNot refuted within these bounds. This does not mean the program is correct."
  let some (r, isFault) := found? | do
    let head := if timedOut then s!"lh_conc_refute: timeout after {opts.timeout} s"
      else "lh_conc_refute: no fault and no violated postcondition found"
    throwError (head ++
      s!"\n  goal:     {tgt}" ++
      s!"\n  domain:   entries with total |·| ≤ {opts.level} over ints {domText hdr.dom}, " ++
        "array lengths from their size expressions (0..4 when read from a global)" ++
      s!"\n  havoc:    {listSrc hdr.havoc}" ++
      s!"\n  bounds:   fuel {opts.fuel} steps, preemption bound {opts.preempt}, segment {opts.segment}, " ++
        s!"budget {opts.budget} configurations per search" ++
      s!"\n  searched: {entries} entry states ({preFiltered} filtered by pre), {confs} configurations " ++
        s!"(schedules explored up to the visited map), {execs} complete executions, " ++
        s!"{budgetHits} searches stopped by the budget, {secs ms}" ++
      (if postDec?.isNone then "\n  post:     no Decidable instance: only faults were looked for" else "") ++
      trailer)
  -- The witness, checked by the elaborator and the kernel against Semantics.lean.
  let thm := if isFault then "LHL.Conc.not_cholds_of_fault_mkCEntry" else "LHL.Conc.not_cholds_of_post_mkCEntry"
  -- The fault kind is given, not left to unification: an `_err rfl` premise
  -- `evalExpr e σ = .error k` is only checked by evaluation once `k` is known.
  let holes := if isFault then s!"(k := LHL.Fault.{r.o.drop 6}) rfl ?hpre ?hreach"
    else "(σ' := ?σ') rfl ?hpre ?hreach ?hpost"
  let reach := "\n".intercalate (r.lines.map ("    " ++ ·))
  let src := s!"(by\n  refine {thm} (gv := {gvSrc r.g}) (contents := {contentsSrc r.a}) {holes}\n" ++
    s!"  case hreach =>\n{reach}\n" ++
    (if isFault then "" else s!"  case hpost => {decideTac}\n") ++
    s!"  case hpre => {decideTac})"
  let k0 ← IO.monoMsNow
  match ← elabAgainst src tgt with
  | .ok prf =>
    goal.assign prf
    replaceMainGoal []
    let what := if isFault then s!"fault {r.o.drop 6}" else "postcondition violated"
    let what := if replay?.isSome then what ++ " (witness given)" else what
    logInfo m!"lh_conc_refute: {what} after {r.n} steps, preemption bound {r.k}\n  entry:    {entryText r.g r.a}\n  schedule: {scheduleText r.lines}\n  search {secs ms}, check {secs ((← IO.monoMsNow) - k0)}"
  | .error e =>
    throwError ("lh_conc_refute: mirror disagreement: the search found an execution the " ++
      "elaborator rejects against Semantics.lean" ++
      s!"\n  entry:    {entryText r.g r.a}\n  outcome:  {r.o} after {r.n} steps" ++
      s!"\n  error:    {e.take 2000}" ++
      "\n  next:     add the program to tests/ConcDifferential.lean, then fix the clause" ++
      "\n  doc:      docs/lh/conc-opsem.md#mirror-disagreement")

syntax lhConcOpt := " (" ident " := " num ")"
/-- `lh_conc_refute (fuel := n) (preempt := k) (havoc := h) (budget := b) (segment := g) (timeout := s) (level := l)`
    closes `¬ LHL.Conc.CHolds s P` with a kernel-checked execution, or fails with the bounds it
    searched. -/
syntax (name := lhConcRefute) "lh_conc_refute" lhConcOpt* : tactic

def parseOpts (os : Array Syntax) : TacticM Opts := do
  let mut o : Opts := {}
  for x in os do
    let key := x[1].getId.toString
    let some v := x[3].isNatLit? | throwErrorAt x[3] "lh_conc_refute: {key} takes a number"
    match key with
    | "fuel" => o := { o with fuel := v }
    | "preempt" => o := { o with preempt := v }
    | "havoc" => o := { o with havoc := v }
    | "budget" => o := { o with budget := v }
    | "segment" => o := { o with segment := v }
    | "timeout" => o := { o with timeout := v }
    | "level" => o := { o with level := v }
    | _ => throwErrorAt x[1] "lh_conc_refute: unknown option {key} (expected fuel, preempt, havoc, budget, segment, timeout or level)"
  return o

@[tactic lhConcRefute] unsafe def evalConcRefute : Tactic := fun stx => do
  refuteCore (← parseOpts stx[1].getArgs)

syntax lhConcWitOpt := " (" ident " := " term ")"
/-- `lh_conc_refute from (globals := …) (arrays := …) (havoc := […]) (schedule := […]) (fuel := n)`
    replays a given execution, chosen as `#lh_conc_run` chooses steps, and closes
    `¬ LHL.Conc.CHolds s P` with it when its entry satisfies `pre` and it faults or ends outside
    `post`. No search is run; the kernel checks the execution as it checks a found one. -/
syntax (name := lhConcRefuteFrom) "lh_conc_refute" " from" lhConcWitOpt* : tactic

@[tactic lhConcRefuteFrom] unsafe def evalConcRefuteFrom : Tactic := fun stx => do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let some h := tgt.not? | throwError "lh_conc_refute: the goal is not ¬ LHL.Conc.CHolds s P: {tgt}"
  let some pName := (h.getArg! 1).constName?
    | throwError "lh_conc_refute: the program must be a named constant"
  let mut vals : Std.HashMap String String := {}
  let mut fuel := 1000
  for o in stx[2].getArgs do
    let key := o[1].getId.toString
    unless ["globals", "arrays", "havoc", "schedule", "fuel"].contains key do
      throwErrorAt o[1] "lh_conc_refute from: unknown option {key} (expected globals, arrays, havoc, schedule or fuel)"
    if key == "fuel" then
      match o[3].isNatLit? with
      | some n => fuel := n
      | none => throwErrorAt o[3] "lh_conc_refute from: fuel must be a numeral"
    vals := vals.insert key (toString (← PrettyPrinter.ppTerm ⟨o[3]⟩))
  let get k := (vals.get? k).getD "[]"
  let q := s!"lh.conc.replay \{\{{pName}}} \{\{(({get "globals"}) : List (String × Int))}} " ++
    s!"\{\{(({get "arrays"}) : List (String × List Int))}} \{\{(({get "havoc"}) : List Int)}} " ++
    s!"\{\{(({get "schedule"}) : List String)}} {fuel} Out"
  refuteCore {} (some q)

end LambdaHoare.Conc
