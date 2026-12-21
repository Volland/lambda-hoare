import LambdaHoareRust.Proof.WpSound
import LambdaHoareRust.Proof.Inv
import LambdaHoareRust.Proof.Arith
import LambdaHoareRust.Proof.Index
import LambdaHoareRust.Proof.ArithTac

/-!
The Lean half of `lh_rs_wp`: it runs a proof plan, one `Wp` rule per statement as ELPI's
`rust/elpi/lh_rs_proof.elpi` chooses it, and closes what each rule leaves:
* a sequence's intermediate assertion `M` is `fun τ => Wp F Γ B Q τ`, found by `refine`'s unifier
  (higher-order pattern unification, as in ELPI);
* a rule's relational premises are inverted symbolically by `rs_inv`; judgments with several
  live cases are split, and the cases arithmetic refutes are closed by `rs_arith`;
* the outcomes left at the end are judged by the specification (`retQ`).
Untrusted: it only builds terms, checked by the kernel against `Wp.sound`.
-/

namespace LambdaHoare.Rust.Proof
open Lean Meta Elab Tactic LambdaHoare.Rust.Llbc

/-- A sequence's continuation: an `o_ok` outcome meets the intermediate assertion. -/
theorem good_ok {M : St → Prop} {Q : Outcome → Prop} {τ : St} (h : M τ) :
    Good (onOk M Q) (.o_ok τ) :=
  .inr ⟨h, fun _ e => nomatch e⟩

/-- A proof plan: the `Wp` rule for each statement of a body, in the statement's shape. -/
inductive Plan where
  /-- A rule with no sub-statement: `nop`, `assign`, `live`, `dead`, `mention`, `drop`, `assert`,
  `brk`, `cont`, `ret`, `call_rel`. -/
  | leaf (rule : String)
  /-- `Wp.seq`, its assertion left to unification. -/
  | seq (a b : Plan)
  /-- `Wp.loop` with the certificate's invariant number `inv` (pre-order). -/
  | loop (inv : Nat) (body : Plan)
  /-- `Wp.switch` or `Wp.switchd` (`rule`), then `WpCases` with a plan per case, the default last. -/
  | switch (rule : String) (cases : List Plan)
  deriving Inhabited, Repr

/-- How many cases-splits `rsSplit` makes along one branch. -/
def splitDepth : Nat := 4

/-- Whether `e` is a hypothesis judgment of the signature that a split may invert. -/
def splittable (ty : Expr) : MetaM Bool := do
  let ty ← instantiateMVars ty
  unless ty.getAppFn.isConst do return false
  let n := ty.getAppFn.constName!
  unless (`LambdaHoare.Rust.Llbc).isPrefixOf n do return false
  unless ← isProp ty do return false
  let some (.inductInfo _) := (← getEnv).find? n | return false
  return !keptJudgments.contains n

/-- Try to close the main goal by arithmetic (`rs_arith` on `False`). -/
def tryArith : TacticM Bool := do
  let saved ← saveState
  try
    evalTactic (← `(tactic| (exfalso; rs_arith)))
    if (← getGoals).isEmpty then return true
    saved.restore; return false
  catch e =>
    if (← IO.getEnv "LH_RS_TRACE").isSome then
      IO.eprintln s!"arith failed: {(← e.toMessageData.toString).take 600}"
    saved.restore; return false

/-- The typing definitions a precondition unfolds to. -/
def tyConsts : List Name :=
  [``ArgsTy, ``Val.HasTy, ``Val.AllTy, ``Val.VariantTy, ``Val.FieldsTy]

/-- The variable a typing hypothesis waits on to unfold: the value of `HasTy v t` (not for
slices, whose elements stay symbolic), the variant number of `VariantTy fs n vs`, the fields of
`FieldsTy fs ts`. -/
def tyStuck? (ty : Expr) : MetaM (Option FVarId) := do
  let ty ← instantiateMVars ty
  if ty.isAppOfArity ``ArgsTy 2 then
    let as ← whnfR (ty.getArg! 0)
    if as.isFVar then return some as.fvarId!
    if as.isAppOfArity ``List.cons 3 && (as.getArg! 1).isFVar then return some (as.getArg! 1).fvarId!
  if ty.isAppOfArity ``Val.HasTy 2 then
    let v := ty.getArg! 0
    let t ← whnf (ty.getArg! 1)
    if v.isFVar && !t.isAppOf ``Ty.slice && !t.isConstOf ``Ty.any then return some v.fvarId!
  if ty.isAppOfArity ``Val.VariantTy 3 then
    let n := ty.getArg! 1
    if n.isFVar then return some n.fvarId!
  if ty.isAppOfArity ``Val.FieldsTy 2 then
    let fs := ty.getArg! 0
    if fs.isFVar then return some fs.fvarId!
  return none

/-- Split the argument values by their types: case on a value a typing hypothesis waits on,
unfold the typing definitions, drop the cases they rule out; at most `fuel` splits deep. -/
partial def rsTypes (fuel : Nat := 8) : TacticM Unit := do
  let gs ← getGoals
  let mut out := []
  for g in gs do
    setGoals [g]
    evalTactic (← `(tactic| try simp only [ArgsTy, Val.HasTy, Val.AllTy, Val.VariantTy,
      Val.FieldsTy, Ity.width, true_and, and_true, and_self] at *))
    if (← getGoals).isEmpty then continue
    liftMetaTactic fun g => return [← g.casesAnd]
    for g' in ← getGoals do
      let stuck ← g'.withContext do
        for d in (← getLCtx) do
          if d.isImplementationDetail then continue
          if let some v ← tyStuck? d.type then return some v
        return none
      match stuck, fuel with
      | some v, k + 1 =>
        let subs ← g'.cases v
        setGoals (subs.toList.map (·.mvarId))
        rsTypes k
        out := out ++ (← getGoals)
      | _, _ => out := out ++ [g']
  setGoals out

/-- Run `k`; with `LH_RS_TIMES=<file>`, append what it was and how long it took (ms) to the file. -/
def timed {m : Type → Type} {α : Type} [Monad m] [MonadLiftT IO m] (what : String) (k : m α) : m α := do
  let t0 ← (IO.monoMsNow : IO Nat)
  if let some f ← (IO.getEnv "LH_RS_TIMES" : IO _) then
    (do
      let h ← IO.FS.Handle.mk f .append
      h.putStrLn s!"start {what}"
      h.flush : IO Unit)
  let r ← k
  let t1 ← (IO.monoMsNow : IO Nat)
  if let some f ← (IO.getEnv "LH_RS_TIMES" : IO _) then
    (do
      let h ← IO.FS.Handle.mk f .append
      h.putStrLn s!"{what}\t{t1 - t0}"
      h.flush : IO Unit)
  return r

/-- `Vatb es B [] w st` (element `B` of a list) with `es.AllTy (.int t)`: split on whether `B` is
in bounds (`Vatb.typed`); in bounds the read succeeds with `es.nth B.toNat = some w` and `w` an
integer of type `t`, out of bounds it is stuck. The bit-level walk is never unrolled. -/
def indexTyped (g : MVarId) : MetaM (List MVarId) := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Vatb 5 && (ty.getArg! 2).isConstOf ``Rpath.rp_nil do continue
    let es := ty.getArg! 0
    let B := ty.getArg! 1
    for e in (← getLCtx) do
      let et ← instantiateMVars e.type
      unless et.isAppOfArity ``Val.AllTy 2 && et.getArg! 0 == es do continue
      let tt ← whnfR (et.getArg! 1)
      unless tt.isAppOfArity ``Ty.int 1 do continue
      let spec ← mkAppM ``Vatb.typed #[e.toExpr, d.toExpr]
      let g ← g.clear d.fvarId
      let (sf, g) ← g.note `hidx spec
      -- split on `B.toNat < es.len`
      let bn ← mkAppM ``Bits.toNat #[B]
      let el ← mkAppM ``Val.len #[es]
      let em ← mkAppM ``Nat.lt_or_ge #[bn, el]
      let (ef, g) ← g.note `hbnd em
      let subs ← g.cases ef
      let mut out := []
      for (sg, inb) in subs.toList.zip [true, false] do
        let g := sg.mvarId
        let some hb := sg.fields[0]? | out := out ++ [g]; continue
        let g ← g.withContext do
          let sfE := (sg.subst.get sf)
          let part ← mkAppM (if inb then ``And.left else ``And.right) #[sfE]
          let res := mkApp part hb
          let (r, g) ← g.note `hidx (← instantiateMVars res)
          if inb then
            let gs ← g.casesAnd
            pure gs
          else
            let _ := r
            pure g
        -- substitute the read state
        let g ← g.withContext do
          let mut g := g
          for h in (← getLCtx) do
            let hty ← instantiateMVars h.type
            if let some (_, l, r) := hty.eq? then
              if l.isFVar && (r.isConstOf ``Vst.vs_ok || r.isConstOf ``Vst.vs_stuck) then
                try g ← (← substCore g h.fvarId (symm := false) (tryToSkip := true)).2 |> pure
                catch _ => pure ()
          return g
        -- the element's type
        let g ← g.withContext do
          let mut g := g
          for h in (← getLCtx) do
            let hty ← instantiateMVars h.type
            if let some (_, l, _) := hty.eq? then
              if l.isAppOfArity ``Val.nth 2 then
                let pf ← mkAppM ``Val.AllTy.nth #[e.toExpr, h.toExpr]
                let (_, g') ← g.note `hety pf
                g := g'
          return g
        out := out ++ [g]
      return out
  return [g]

/-- `Strip v w` with `v` typed as an integer or a list of integers: `w` is `v` (`Strip.plain`).
Replaces the hypothesis by the substitution, so the symbolic list is never case-split. -/
def stripTyped (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Strip 2 do continue
    let v := ty.getArg! 0
    let w := ty.getArg! 1
    unless w.isFVar do continue
    let mut proof? : Option Expr := none
    for e in (← getLCtx) do
      let et ← instantiateMVars e.type
      if (et.isAppOfArity ``Val.AllTy 2 || et.isAppOfArity ``Val.HasTy 2) && et.getArg! 0 == v then
        let t ← whnfR (et.getArg! 1)
        unless t.isAppOfArity ``Ty.int 1 do continue
        let allT ← mkAppM ``Val.AllTy #[v, t]
        let hasT ← mkAppM ``Val.HasTy #[v, t]
        let side ← if et.isAppOfArity ``Val.AllTy 2 then mkAppOptM ``Or.inl #[allT, hasT, e.toExpr]
          else mkAppOptM ``Or.inr #[allT, hasT, e.toExpr]
        proof? := some (← mkAppM ``Strip.plain #[side, d.toExpr])
        break
    let some pf := proof? | continue
    let (eq, g') ← g.note `hstrip pf
    let g' ← try g'.clear d.fvarId catch _ => pure g'
    g := g'
    try g ← (← substCore g eq (symm := false) (tryToSkip := true)).2 |> pure
    catch _ => pure ()
  return g

/-- Symbolic inversion of the main goal's hypotheses (`rs_inv`), then: a goal arithmetic refutes
is closed; otherwise a judgment with several live cases is split and each case treated the same
way, at most `depth` times. Returns the goals left. -/
partial def rsSplit (depth : Nat := splitDepth) : TacticM (List MVarId) := do
  timed "rs_inv" (try evalTactic (← `(tactic| rs_inv)) catch _ => pure ())
  let gs ← getGoals
  let mut out := []
  let mut gs2 := []
  for g in gs do
    let ig ← timed "indexTyped" (try indexTyped g catch _ => pure [g])
    if ig == [g] then gs2 := gs2 ++ [g]; continue
    for g' in ig do
      setGoals [g']
      timed "rsTypes" (try rsTypes catch _ => pure ())
      gs2 := gs2 ++ (← getGoals)
  let gs := gs2
  for g in gs do
    let g ← timed "stripTyped" (try stripTyped g catch _ => pure g)
    setGoals [g]
    let closed ← timed "tryArith" tryArith
    if closed then
      if (← IO.getEnv "LH_RS_TRACE").isSome then IO.eprintln "arith closed"
      continue
    if depth = 0 then out := out ++ [g]; continue
    let hyps := (← g.getDecl).lctx.decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
    let mut split := false
    for h in hyps.reverse do
      unless ← g.withContext (splittable h.type) do continue
      let saved ← saveState
      try
        let subs ← timed s!"cases {(← instantiateMVars h.type).getAppFn.constName?.getD `_}" (g.cases h.fvarId)
        if subs.size < 2 then saved.restore; continue
        if (← IO.getEnv "LH_RS_TRACE").isSome then
          IO.eprintln s!"split d{depth} {(← instantiateMVars h.type).getAppFn.constName!} -> {subs.size}"
          if depth == splitDepth then
            g.withContext do
              IO.eprintln s!"   on {(← ppExpr (← instantiateMVars h.type)).pretty.take 200}"
              for d in (← getLCtx) do
                let ty ← instantiateMVars d.type
                if ty.getAppFn.constName?.any (fun n => n.toString.endsWith "Ty" || n.toString.endsWith "Vatb" || n.toString.endsWith "Strip" || n.toString.endsWith "Vlen") then
                  IO.eprintln s!"   ty {(← ppExpr ty).pretty.take 200}"
              if (← IO.getEnv "LH_RS_STOP").isSome then throwError "stop"
        split := true
        for sg in subs do
          setGoals [sg.mvarId]
          out := out ++ (← rsSplit (depth - 1))
        break
      catch _ => saved.restore
    unless split do out := out ++ [g]
  setGoals out
  return out


/-- Apply leaf rule `r` to the main goal and close its premises symbolically. -/
def runLeaf (r : String) : TacticM (List MVarId) := do
  if r == "absurd" then
    evalTactic (← `(tactic| exfalso))
    let left ← rsSplit
    unless left.isEmpty do
      if (← IO.getEnv "LH_RS_TRACE").isSome then
        left.head!.withContext do
          for d in (← getLCtx) do
            if d.isImplementationDetail then continue
            let ty ← instantiateMVars d.type
            if (← isProp ty) && ty.approxDepth.toNat < 40 then
              IO.eprintln s!"  {d.userName} : {(← ppExpr ty).pretty.take 400}"
      throwError "lh_rs_wp: a statement that faults (s_ub, s_panic, s_nomatch) may be reached:\n{← left.head!.getType}"
    return []
  let tac ← match r with
    | "nop" => `(tactic| refine Wp.nop ?_)
    | "mention" => `(tactic| refine Wp.mention ?_)
    | "ret" => `(tactic| refine Wp.ret ?_)
    | "brk" => `(tactic| refine Wp.brk ?_)
    | "cont" => `(tactic| refine Wp.cont ?_)
    | "live" => `(tactic| refine Wp.live (fun _ _ => ?_))
    | "dead" => `(tactic| refine Wp.dead (fun _ _ => ?_))
    | "drop" => `(tactic| refine Wp.drop (fun _ _ => ?_))
    | "assign" => `(tactic| refine Wp.assign (fun _ _ _ _ => ?_))
    | "assert" => `(tactic| refine Wp.assert (fun _ _ _ _ => ?_))
    | "call_rel" => `(tactic| refine Wp.call_rel (fun _ _ _ _ => ?_))
    | _ => throwError "lh_rs_wp: no Wp rule {r}"
  try timed s!"refine {r}" (evalTactic tac)
  catch e => throwError "lh_rs_wp: rule Wp.{r} does not apply: {e.toMessageData}"
  rsSplit

mutual
/-- Run plan `p` on the main goal `Wp F Γ s Q S`; return the goals left, each an outcome to be
judged by `Q` (`Good Q o`). -/
partial def runPlan (p : Plan) : TacticM (List MVarId) := do
  match p with
  | .leaf r => runLeaf r
  | .seq a b =>
    timed "refine seq" (evalTactic (← `(tactic| refine Wp.seq _ ?_ (fun _ h => h))))
    let gs ← runPlan a
    let mut out := []
    for g in gs do
      setGoals [g]
      let saved ← saveState
      try
        -- only on a normal outcome: unifying any other with `o_ok` can unfold without end
        let tgt := (← g.getType).cleanupAnnotations
        unless tgt.isAppOfArity ``Good 2 do throwError "not a Good goal"
        let o ← instantiateMVars (tgt.getArg! 1)
        unless o.isAppOfArity ``Outcome.o_ok 1 do throwError "not a normal outcome"
        timed "good_ok" (evalTactic (← `(tactic| refine good_ok ?_)))
        evalTactic (← `(tactic| try dsimp only))
      catch _ =>
        saved.restore
        out := out ++ [g]
        continue
      out := out ++ (← runPlan b)
    setGoals out
    return out
  | .loop _ _ => throwError "lh_rs_wp: loops need a certificate invariant (Wp.loop)"
  | .switch r cases =>
    let tac ← match r with
      | "switch" => `(tactic| refine Wp.switch (fun _ h => ?_) (fun _ _ h => ?_))
      | _ => `(tactic| refine Wp.switchd (fun _ h => ?_) (fun _ _ h => ?_))
    evalTactic tac
    let [gf, gc] ← getGoals | throwError "lh_rs_wp: Wp.{r}: unexpected premises"
    -- the scrutinee does not fault
    setGoals [gf]
    let left ← rsSplit
    unless left.isEmpty do
      throwError "lh_rs_wp: rule Wp.{r}: the scrutinee may fault:\n{← left.head!.getType}"
    setGoals [gc]
    let gs ← rsSplit
    let mut out := []
    for g in gs do
      setGoals [g]
      out := out ++ (← runCases cases)
    setGoals out
    return out

/-- Run the plans of a switch's cases on the main goal `WpCases F Γ Cs V Q S`. -/
partial def runCases (ps : List Plan) : TacticM (List MVarId) := do
  match ps with
  | [] => throwError "lh_rs_wp: a switch with no cases"
  | [p] =>
    -- the default (`s_default`), or a last case followed by the default
    let saved ← saveState
    let isDefault ← try
        evalTactic (← `(tactic| refine WpCases.default ?_))
        pure true
      catch _ => saved.restore; pure false
    if isDefault then runPlan p else runCase p []
  | p :: rest => runCase p rest
where
  runCase (p : Plan) (rest : List Plan) : TacticM (List MVarId) := do
    evalTactic (← `(tactic| refine WpCases.case (fun _ h e => ?_) (fun _ h e => ?_)))
    let [gh, gm] ← getGoals | throwError "lh_rs_wp: WpCases.case: unexpected premises"
    let mut out := []
    setGoals [gh]
    evalTactic (← `(tactic| subst e))
    for g in ← rsSplit do
      setGoals [g]
      out := out ++ (← runPlan p)
    setGoals [gm]
    evalTactic (← `(tactic| subst e))
    for g in ← rsSplit do
      setGoals [g]
      out := out ++ (← runCases rest)
    return out
end

/-- Unfold hypothesis `h` to weak-head normal form at reducible transparency (a generated
specification's `pre` to its `match`). -/
elab "whnfR_at " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty ← whnfR (← instantiateMVars d.type)
  liftMetaTactic fun g => return [← g.replaceLocalDeclDefEq d.fvarId ty]

/-- The goal at weak-head normal form, reducible transparency. -/
elab "whnfR_goal" : tactic => liftMetaTactic fun g => do
  return [← g.replaceTargetDefEq (← whnfR (← instantiateMVars (← g.getType)))]

/-- A function's entry in its table: `Lookup_fn F g D`. -/
macro "rs_lookup" : tactic => `(tactic| repeat (first
  | exact Lookup_fn.lookup_fn_body
  | refine Lookup_fn.lookup_fn_body_miss ?_ (by repeat constructor)
  | refine Lookup_fn.lookup_fn_opaque_miss ?_ (by repeat constructor)
  | refine Lookup_fn.lookup_fn_builtin_miss ?_ (by repeat constructor)))

/-- A closed goal (no free variables once its premises are introduced), by `rfl` or `decide`;
fails at once on any other goal, where unfolding could run without end. -/
elab "rs_closed" : tactic => do
  evalTactic (← `(tactic| intros))
  let tgt ← instantiateMVars (← getMainTarget)
  if tgt.hasFVar || tgt.hasMVar then throwError "rs_closed: the goal is not closed"
  evalTactic (← `(tactic| first | exact rfl | decide))

/-- What a postcondition asks, once the outcome is known: arithmetic, or computation on closed
values. -/
macro "rs_post" : tactic => `(tactic| first
  | rs_arith
  | omega
  | rs_closed
  -- a premise that compares values of different constructors (another enum variant)
  | (simp only [Val.v_adt.injEq, Val.v_int.injEq, Val.v_cons.injEq, Num.s.injEq, reduceCtorEq,
      false_and, and_false, false_implies, true_implies, forall_const, and_self, implies_true]
     first | done | rs_arith | rs_closed))

/-- The outcome `o` of the whole body is acceptable: `Good (retQ spec as) o`, under the
sequence's `onOk`s. -/
macro "rs_close_ret" : tactic => `(tactic| first
  | exact Or.inl rfl
  | (refine Or.inr ⟨?_, fun _ e => nomatch e⟩
     try simp only [onOk]
     intro c hr
     rs_inv
     first
     | exact Or.inl rfl
     | (right
        refine ⟨_, _, rfl, ?_⟩
        whnfR_goal
        simp only [mutFinals, callerLocal, callerLocal.nth, List.length, List.range,
          List.range.loop, List.zip, List.zipWith, List.filterMap]
        rs_post)))

/-- With `LH_RS_TIMES=<file>`, append a marker line to the file. -/
def mark (what : String) : IO Unit := do
  if let some f ← IO.getEnv "LH_RS_TIMES" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"mark {what}"
    h.flush

/-- `rs_close_ret`, step by step (each step timed under `LH_RS_TIMES`). -/
def closeRet : TacticM Unit := do
  -- `Good Q o` with `o` the environment outcome: by `Or.inl rfl`, decided on the syntax only
  let tgt := (← getMainTarget).cleanupAnnotations
  if tgt.isAppOfArity ``Good 2 && (← instantiateMVars (tgt.getArg! 1)).isConstOf ``Outcome.o_env then
    evalTactic (← `(tactic| exact Or.inl rfl))
    return
  timed "cr refine" (evalTactic (← `(tactic| refine Or.inr ⟨?_, fun _ e => nomatch e⟩)))
  timed "cr onOk" (evalTactic (← `(tactic| try simp only [onOk])))
  evalTactic (← `(tactic| intro c hr))
  timed "cr rs_inv" (evalTactic (← `(tactic| rs_inv)))
  mark s!"cr goals {(← getGoals).length}"
  for g in ← getGoals do
    setGoals [g]
    mark "cr goal"
    -- `c = .co_env ∨ …` with `c` the environment completion
    let tgt := (← getMainTarget).cleanupAnnotations
    if let some (l, _) := tgt.app2? ``Or then
      if let some (_, c, _) := l.eq? then
        if (← instantiateMVars c).isConstOf ``Cres.co_env then
          evalTactic (← `(tactic| exact Or.inl rfl))
          continue
    evalTactic (← `(tactic| right))
    -- the outcome must be a return: `∃ st v, c = .co_ret st v ∧ …` with `c` a `co_ret`
    let ok ← do
      let tgt := (← getMainTarget).cleanupAnnotations
      let some (_, b1) := tgt.app2? ``Exists |>.map (fun (a, b) => (a, b)) | pure false
      let .lam _ _ b1 _ := b1 | pure false
      let some (_, b2) := b1.app2? ``Exists | pure false
      let .lam _ _ b2 _ := b2 | pure false
      let some (eq, _) := b2.app2? ``And | pure false
      let some (_, l, _) := eq.eq? | pure false
      pure ((← instantiateMVars l).isAppOfArity ``Cres.co_ret 2)
    mark s!"cr ret? {ok}"
    unless ok do throwError "rs_close_ret: the outcome is not a return"
    timed "cr exists" (evalTactic (← `(tactic| with_reducible refine ⟨_, _, rfl, ?_⟩)))
    timed "cr whnfR" (evalTactic (← `(tactic| whnfR_goal)))
    timed "cr simp" (evalTactic (← `(tactic| simp only [mutFinals, callerLocal, callerLocal.nth,
      List.length, List.range, List.range.loop, List.zip, List.zipWith, List.filterMap])))
    timed "cr rs_post" (evalTactic (← `(tactic| rs_post)))
    unless (← getGoals).isEmpty do throwError "rs_close_ret: post not closed"

/-- Prove `FnHolds ext F g spec`, with no contracts for callees, by the plan `p` for `g`'s body.
Throws with the goals left when the plan does not close. -/
def runFn (p : Plan) : TacticM Unit := do
  timed "pre: apply fnProvable_holds (Γ" (evalTactic (← `(tactic| apply fnProvable_holds (Γ := fun _ => none))))
  timed "pre: refine ⟨fun _ _ h => (by " (evalTactic (← `(tactic| refine ⟨fun _ _ h => (by cases h), ?_, ?_, ?_, ?_⟩)))
  let gs ← getGoals
  let [_, _, gl, gb] := gs | throwError "lh_rs_wp: unexpected FnProvable shape ({gs.length} goals)"
  setGoals [gl]
  timed "pre: rs_lookup" (evalTactic (← `(tactic| rs_lookup)))
  unless (← getGoals).isEmpty do throwError "lh_rs_wp: the function is not a body in the table"
  setGoals [gb]
  timed "pre: intro args tr hpre htr Fr" (evalTactic (← `(tactic| intro args tr hpre htr Fr K hm)))
  timed "pre: whnfR_at hpre" (evalTactic (← `(tactic| whnfR_at hpre)))
  timed "pre: obtain ⟨hty, hpre⟩ := hpr" (evalTactic (← `(tactic| obtain ⟨hty, hpre⟩ := hpre)))
  timed "pre: whnfR_at hpre" (evalTactic (← `(tactic| whnfR_at hpre)))
  timed "pre: try split at hpre" (evalTactic (← `(tactic| try split at hpre)))
  timed "pre: all_goals try exact hpre." (evalTactic (← `(tactic| all_goals try exact hpre.elim)))
  rsTypes
  let entries ← getGoals
  let mut left := []
  for g in entries do
    setGoals [g]
    evalTactic (← `(tactic| simp only [argsOf, List.length, List.range, List.range.loop, List.zip,
      List.zipWith, List.map, vlist, Arg.value, num] at hm))
    timed "pre: rs_inv" (evalTactic (← `(tactic| rs_inv)))
    timed "pre: refine ⟨rfl, fun Fs N' Tr" (evalTactic (← `(tactic| refine ⟨rfl, fun Fs N' Tr hE => ?_⟩)))
    evalTactic (← `(tactic| simp only [entryState, List.length, List.range, List.range.loop,
      List.zip, List.zipWith, List.map, vlist, Arg.lender, num] at hE))
    timed "pre: cases hE" (evalTactic (← `(tactic| cases hE)))
    for r in ← runPlan p do
      setGoals [r]
      try timed "rs_close_ret" closeRet
      catch _ => mark "close failed"; left := left ++ [r]
  mark s!"left {left.length}"
  unless left.isEmpty do
    -- printed shallowly: a residual goal can hold a continuation too large to print in full
    let shown ← left.mapM fun g => g.withContext do
      let mut lines : Array String := #[]
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if ty.approxDepth.toNat < 24 && (← isProp ty) then
          lines := lines.push s!"{d.userName} : {(← ppExpr ty).pretty.take 300}"
        else if (← isProp ty) then
          let args ← ty.getAppArgs.toList.mapM fun a => do
            let a ← instantiateMVars a
            if a.approxDepth.toNat < 12 then pure (toString (← ppExpr a))
            else pure s!"<{a.getAppFn.constName?.getD `_}>"
          lines := lines.push s!"{d.userName} :: {ty.getAppFn.constName?.getD `_} {args}"
      let tgt ← instantiateMVars (← g.getType)
      let ts ← withOptions (fun o => o.setBool `pp.deepTerms false) do ppExpr tgt
      lines := lines.push s!"⊢ {ts.pretty.take 600}"
      let tgt' := tgt.cleanupAnnotations
      if tgt'.isAppOfArity ``Good 2 then
        let o ← whnfR (tgt'.getArg! 1)
        let os ← withOptions (fun o => o.setBool `pp.deepTerms false) do ppExpr o
        lines := lines.push s!"  outcome: {os.pretty.take 800}"
      let s := "\n".intercalate lines.toList
      if let some f ← (IO.getEnv "LH_RS_GOAL" : IO _) then
        let h ← IO.FS.Handle.mk f .append
        h.putStrLn (s ++ "\n----")
        h.flush
      return m!"{s}"
    throwError m!"lh_rs_wp: {left.length} goal(s) left:\n{MessageData.joinSep shown "\n\n"}"
  setGoals []

/-- `lh_rs_wp_plan p`: `runFn` with the plan `p`, a closed term of type `Plan`. -/
syntax (name := lhRsWpPlan) "lh_rs_wp_plan " term : tactic

@[tactic lhRsWpPlan] def evalLhRsWpPlan : Tactic := fun stx => do
  let e ← Term.elabTermEnsuringType stx[1] (mkConst ``Plan)
  let p ← unsafe evalExpr Plan (mkConst ``Plan) (← instantiateMVars e)
  withMainContext (runFn p)

end LambdaHoare.Rust.Proof
