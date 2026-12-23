import LambdaHoareRust.Proof.WpSound
import LambdaHoareRust.Proof.Inv
import LambdaHoareRust.Proof.Arith
import LambdaHoareRust.Proof.Index
import LambdaHoareRust.Proof.ArithTac
import LambdaHoareRust.Proof.Cert
import LambdaHoareRust.Std.Computes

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
  return !keptJudgments.contains n && !LambdaHoare.Rust.Det.openInputs keptOpen ty
    && !(← LambdaHoare.Rust.Det.typedWalk ty)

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

/-- The variable a typing hypothesis waits on to unfold: the value of `HasTy v t` (for a slice
too: the value is an array, its elements stay symbolic), the variant number of
`VariantTy fs n vs`, the fields of `FieldsTy fs ts`. -/
def tyStuck? (ty : Expr) : MetaM (Option FVarId) := do
  let ty ← instantiateMVars ty
  if ty.isAppOfArity ``ArgsTy 2 then
    let as ← whnfR (ty.getArg! 0)
    if as.isFVar then return some as.fvarId!
    if as.isAppOfArity ``List.cons 3 && (as.getArg! 1).isFVar then return some (as.getArg! 1).fvarId!
  if ty.isAppOfArity ``Val.HasTy 2 then
    let v := ty.getArg! 0
    let t ← whnf (ty.getArg! 1)
    if v.isFVar && !t.isConstOf ``Ty.any then return some v.fvarId!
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

/-- With `LH_RS_TIMES=<file>`, append a marker line to the file. -/
def mark (what : String) : IO Unit := do
  if let some f ← IO.getEnv "LH_RS_TIMES" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn s!"mark {what}"
    h.flush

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

/-- Once the trace's answer is split (`r_val V` or `r_panic`), simplify the contract fact
`lh_hpost` (`useTrace`) and invert again: an answer the contract excludes closes its case. -/
def contractAnswer : TacticM Unit := do
  let hp := mkIdent `lh_hpost
  let ok ← (try
      evalTactic (← `(tactic| simp only [reduceCtorEq, Ret.r_val.injEq, false_or, or_false] at $hp:ident))
      pure true
    catch _ => pure false)
  if ok && !(← getGoals).isEmpty then
    timed "rs_inv" (try evalTactic (← `(tactic| rs_inv)) catch _ => pure ())

/-- A contract's precondition on the call's arguments: computed, or its witnesses read off the
arguments and the rest from the context (`x.len = 8`). -/
syntax "rs_pre" : tactic
macro_rules | `(tactic| rs_pre) => `(tactic| first
  | trivial
  | rfl
  | assumption
  | (refine ⟨_, rfl, ?_⟩; rs_pre)
  | (refine ⟨?_, ?_⟩ <;> rs_pre)
  | rs_arith)

/-- Unpack the contract fact `h`: the equations and witnesses of its conjunctions and existentials
become hypotheses, for the inversion that follows to substitute. -/
partial def unpack (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let ty ← whnfR (← instantiateMVars (← h.getType))
  if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then
    let #[s] ← g.cases h | return g
    let mut g := s.mvarId
    for f in s.fields.reverse do
      let f := s.subst.apply f
      if f.isFVar then
        if (← g.withContext do isProp (← inferType f)) then g ← unpack g f.fvarId!
    return g
  return g

/-- Evaluate `e : Option α` to `some v`, proving each condition it branches on with `rs_pre`: the value
and a proof of `e = some v`; `none` when a condition or a match is undecided. -/
partial def evalSome (e : Expr) (fuel : Nat := 40) : TacticM (Option (Expr × Expr)) := do
  let e ← whnfCore (← instantiateMVars e)
  if fuel == 0 then return none
  if e.isAppOfArity ``Option.some 2 then return some (e, ← mkEqRefl e)
  if e.isAppOfArity ``ite 5 then
    let #[α, c, inst, t, f] := e.getAppArgs | return none
    let prove (p : Expr) : TacticM (Option Expr) := do
      let s ← saveState
      let gs ← getGoals
      let m ← mkFreshExprSyntheticOpaqueMVar p
      try
        setGoals [m.mvarId!]
        evalTactic (← `(tactic| rs_pre))
        unless (← getGoals).isEmpty do throwError "open goals"
        setGoals gs
        return some (← instantiateMVars m)
      catch _ => s.restore; return none
    for (p, lem, x) in [(c, ``if_pos, t), (mkNot c, ``if_neg, f)] do
      if let some h ← prove p then
        let some (v, hv) ← evalSome x (fuel - 1) | return none
        let hi := mkAppN (mkConst lem [← getLevel α]) #[c, inst, h, α, t, f]
        return some (v, ← mkEqTrans (← mkExpectedTypeHint hi (← mkEq e x)) hv)
    return none
  match ← unfoldDefinition? e with
  | some e' => evalSome e' (fuel - 1)
  | none => return none

/-- For a contract fact `h : ∀ c, ext g = some c → c.pre as → c.post as r o` whose contract is
`computes f`: the answer `r = v ∧ o = o'` that `f as` gives, as `lh_hpost`. `false` when the
contract is of another form or its value is undecided. -/
def useComputes (h : FVarId) : TacticM Bool := withMainContext do
  let .forallE _ _ (.forallE _ eqn _ _) _ ← instantiateMVars (← h.getType) | return false
  let some (_, l, _) := eqn.eq? | return false
  let c ← whnf l
  unless c.isAppOfArity ``Option.some 2 do return false
  let c ← whnfCore c.appArg!
  let mut d := c
  for _ in [0:4] do
    if d.isAppOfArity ``Std.computes 1 then break
    let some d' ← unfoldDefinition? d | return false
    d ← whnfCore d'
  unless d.isAppOfArity ``Std.computes 1 do return false
  let hc := mkApp2 (.fvar h) c (← mkEqRefl (← mkAppM ``Option.some #[c]))
  let .forallE _ pre _ _ ← instantiateMVars (← inferType hc) | return false
  let as := pre.appArg!
  let some (v, e) ← evalSome (mkApp d.appArg! as) | return false
  let e ← mkExpectedTypeHint e (← mkEq (mkApp d.appArg! as) v)
  let p ← mkAppM ``Std.computes_use #[hc, e]
  let (_, g) ← (← getMainGoal).note `lh_hpost p
  replaceMainGoal [g]
  -- a list with an integer appended is a list of integers again (`Vec::push`)
  let grown := (v.find? fun e => e.isAppOfArity ``vlist 1 && e.appArg!.isAppOfArity ``HAppend.hAppend 6)
  if let some l := grown then
    let ls ← PrettyPrinter.delab l
    try evalTactic (← `(tactic| have := show Val.AllTy $ls (.int _) from
      Val.AllTy.push (by first | rfl | assumption | rs_arith) (by assumption)))
    catch e => mark s!"no type for the longer list: {(← e.toMessageData.toString).take 600}"
  return true

-- @tg: implements:: [[openspec:rs-proof#Opaque-call rule]]
/-- Contract facts from the trace (`Wp.call_rel`'s opaque case): a hypothesis
`TraceOk ext (tr_cons (ev G As R Xs) rest)` becomes `TraceOk ext rest` and, when `ext G` is a
contract whose precondition `trivial` proves, its postcondition for `As R Xs` (definitions of
`Statement.lean` only). When `ext G` is not a contract nothing is learned: the answer stays free,
a panic included. `true` when a hypothesis was used. Untrusted: it only builds terms. -/
partial def useTrace : TacticM Bool := withMainContext do
  let g ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``TraceOk 2 do continue
    let tr ← whnfR ty.appArg!
    unless tr.isAppOfArity ``Llbc.Trace.tr_cons 2 do continue
    let hl ← mkAppM ``And.left #[d.toExpr]
    let hr ← mkAppM ``And.right #[d.toExpr]
    let (_, g1) ← g.note `lh_hcall hl
    let (_, g2) ← g1.note `lh_htr hr
    let g3 ← (try g2.clear d.fvarId catch _ => pure g2)
    replaceMainGoal [g3]
    let hc := mkIdent `lh_hcall
    try
      let hp := mkIdent `lh_hpost
      let some hd := (← withMainContext getLCtx).findFromUserName? `lh_hcall | throwError "no call fact"
      unless ← useComputes hd.fvarId do
        evalTactic (← `(tactic| (have $hp:ident := $hc _ rfl (by rs_pre); try dsimp only at $hp:ident)))
      evalTactic (← `(tactic| try simp only [reduceCtorEq, Ret.r_val.injEq, false_or, or_false] at $hp:ident))
    catch e => mark s!"contract not used: {(← e.toMessageData.toString).take 1500}"
    try evalTactic (← `(tactic| clear $hc)) catch _ => pure ()
    -- a postcondition stated for the arguments' shape (`∀ b, a = [b] → …`): at these arguments
    let hp := mkIdent `lh_hpost
    let ok ← (try
        evalTactic (← `(tactic| first
          | replace $hp:ident := $hp _ rfl
          | replace $hp:ident := $hp _ _ rfl))
        pure true
      catch e => mark s!"post not specialised: {(← e.toMessageData.toString).take 1500}"; pure false)
    if ok then
      let g ← getMainGoal
      if let some d := (← g.getDecl).lctx.findFromUserName? `lh_hpost then
        replaceMainGoal [← unpack g d.fvarId]
    discard <| useTrace
    return true
  return false

/-- Split an opaque call in the context by `Opq.answer`, take a wrapping operation in its one case
(`Ovm.wrap`), or take a walk of an integer list in its (`Tv.plain`, `Dob.plain`); `none` when there
is none of these. -/
def splitOpq (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Ovm 4 && (ty.getArg! 0).isConstOf ``Om.om_wrap && (ty.getArg! 1).isFVar then
      let (h, g) ← g.note `hwrap (← mkAppM ``Ovm.wrap #[d.toExpr])
      return some [← unpack (← g.clear d.fvarId) h]
    if ← LambdaHoare.Rust.Det.typedWalk ty then
      let lem := if ty.isAppOf ``Tv then ``Tv.plain else ``Dob.plain
      for e in (← getLCtx) do
        let et ← instantiateMVars e.type
        unless et.isAppOfArity ``Val.AllTy 2 && et.getArg! 0 == ty.getArg! 1 do continue
        let some pf ← (try some <$> mkAppM lem #[e.toExpr, d.toExpr] catch _ => pure none) | continue
        let (h, g) ← g.note `hwalk pf
        return some [← unpack (← g.clear d.fvarId) h]
    unless ty.isAppOfArity ``Opq 5 do continue
    let (h, g) ← g.note `hopq (← mkAppM ``Opq.answer #[d.toExpr])
    let g ← g.clear d.fvarId
    let subs ← g.cases h
    return some (← subs.toList.mapM fun s => do
      let some f := s.fields[0]? | return s.mvarId
      unpack s.mvarId (s.subst.apply f).fvarId!)
  return none

/-- Symbolic inversion of the main goal's hypotheses (`rs_inv`), then: a goal arithmetic refutes
is closed; otherwise a judgment with several live cases is split and each case treated the same
way, at most `depth` times. Returns the goals left. -/
partial def rsSplit (depth : Nat := splitDepth) : TacticM (List MVarId) := do
  timed "rs_inv" (try evalTactic (← `(tactic| rs_inv)) catch _ => pure ())
  let mut gsO := []
  let mut todo := ← getGoals
  while !todo.isEmpty do
    let g :: rest := todo | break
    todo := rest
    match ← (try splitOpq g catch _ => pure none) with
    | none => gsO := gsO ++ [g]
    | some gs =>
      setGoals gs
      timed "rs_inv" (evalTactic (← `(tactic| all_goals (try rs_inv))))
      todo := (← getGoals) ++ todo
  setGoals gsO
  let mut gsT := []
  for g in ← getGoals do
    -- the value behind a `&` argument is known only up to `Strip` until here
    setGoals [← timed "stripTyped" (try stripTyped g catch _ => pure g)]
    if ← (try useTrace catch _ => pure false) then
      timed "rs_inv" (try evalTactic (← `(tactic| rs_inv)) catch _ => pure ())
      for g' in ← getGoals do
        setGoals [g']
        contractAnswer
        gsT := gsT ++ (← getGoals)
    else
      gsT := gsT ++ (← getGoals)
  setGoals gsT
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

/-- Rewrite with the context's element reads `es.nth n = some v` (from `rs_inv` on an index), once
the spec's index `Int.toNat (Int.ofNat n)` is `n`; fails when no read rewrites. -/
elab "rs_nth" : tactic => do
  evalTactic (← `(tactic| try simp only [Int.ofNat_eq_natCast, Int.toNat_natCast]))
  let mut done := false
  for d in ← withMainContext getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (_, l, r) := ty.eq? | continue
    unless l.isAppOfArity ``Val.nth 2 && r.isAppOfArity ``Option.some 2 do continue
    try
      try evalTactic (← `(tactic| rw [$(mkIdent d.userName):ident]))
      catch _ =>
        -- an index read as a literal bit string, which the goal has as a number: `(0b…0).toNat` is `0`
        let (_, g) ← withMainContext do (← getMainGoal).note `hread d.toExpr
        replaceMainGoal [g]
        let hr := mkIdent `hread
        evalTactic (← `(tactic| (simp only [reduceBitsToNat] at $hr:ident; rw [$hr:ident])))
      done := true
    catch e => mark s!"rs_nth: {(← e.toMessageData.toString).take 600}"
  unless done do throwError "rs_nth: no element read rewrites the goal"
  evalTactic (← `(tactic| try dsimp only))

/-- `∀ j, j < L → ∃ b, es.nth j = some w ∧ P`: a hypothesis about every element of a list (a
precondition's), recognized on its shape. -/
def eltHyp? (ty : Expr) : Bool := Id.run do
  let .forallE _ (.const ``Nat []) body _ := ty | return false
  let .forallE _ _ concl _ := body | return false
  return concl.isAppOfArity ``Exists 2 && (concl.find? (·.isConstOf ``Val.nth)).isSome

/-- Use the context's facts about every element of a list at the elements the run read: for a
hypothesis `∀ j, j < L → ∃ b, es.nth j = some w ∧ P` and a read `es.nth k = some v`, prove
`k < L` by `rs_arith`, then name `b` and identify `w` with `v` (by `cases` on `some v = some w`).
Each pair once; a pair whose bound `rs_arith` cannot prove is skipped. -/
partial def instElts (g : MVarId) (done : Array (Expr × Expr) := #[]) : TacticM MVarId := do
  let some (g', d) ← g.withContext do
      for h in ← getLCtx do
        if h.isImplementationDetail then continue
        let hty ← instantiateMVars h.type
        unless eltHyp? hty do continue
        for r in ← getLCtx do
          if r.isImplementationDetail then continue
          let rty ← instantiateMVars r.type
          let some (_, l, rhs) := rty.eq? | continue
          unless l.isAppOfArity ``Val.nth 2 && rhs.isAppOfArity ``Option.some 2 do continue
          let k := l.getArg! 1
          if done.any (fun (a, b) => a == hty && b == k) then continue
          let s ← saveState
          try
            let .forallE _ _ body _ := hty | continue
            let ltTy := body.bindingDomain!.instantiate1 k
            let lt ← mkFreshExprSyntheticOpaqueMVar ltTy
            setGoals [lt.mvarId!]
            evalTactic (← `(tactic| rs_arith))
            unless (← getGoals).isEmpty do throwError "bound"
            let (ex, g1) ← g.note `hall (mkApp2 h.toExpr k lt)
            let #[s1] ← g1.cases ex | throwError "exists"
            let #[s2] ← s1.mvarId.cases s1.fields[1]!.fvarId! | throwError "and"
            let g3 ← s2.mvarId.withContext do
              let rd := s2.subst.apply (s1.subst.apply r.toExpr)
              let eq ← mkEqTrans (← mkEqSymm rd) s2.fields[0]!
              let (q, g3) ← s2.mvarId.note `hsame eq
              let gs ← g3.cases q
              return gs[0]?.map (·.mvarId)
            -- `none`: the two reads disagree, the goal is closed
            return some (g3, (hty, k))
          catch _ => s.restore
      return none
    | return g
  match g' with
  | some g' => instElts g' (done.push d)
  -- the reads disagreed: `g` is closed
  | none => return g

elab "rs_inst" : tactic => do
  let g :: rest ← getGoals | throwNoGoalsToBeSolved
  let g' ← instElts g
  setGoals ((if ← g'.isAssigned then [] else [g']) ++ rest)

/-- What a postcondition asks, once the outcome is known: arithmetic, or computation on closed
values, or either after rewriting with the element reads of the context; a sum a loop built up to
the list's length is the list's sum (`Val.sumNat_of_sumTo`). -/
syntax "rs_post" : tactic
macro_rules | `(tactic| rs_post) => `(tactic| first
  | rs_arith
  | omega
  -- before `rs_closed`, whose recursion limit on a symbolic read no alternative catches
  | (rs_nth; first | done | rs_arith | rs_closed)
  -- the elements of a list a contract built (`Vec::push`)
  | exact Std.toList_vlist _
  | rs_closed
  | exact Val.sumNat_of_sumTo ‹_› (by rs_arith)
  -- no iteration ran: the sum is the empty sum (its hypothesis was simplified away)
  | exact Val.sumNat_of_sumTo (k := 0) (by rfl) (by rs_arith)
  -- a largest element (`max_index`'s post over `i32`, as the contract translator writes it)
  | exact Val.isMaxTo_forall_i32 ‹_› (by rs_arith) (by rs_arith) (by rs_arith) ‹_›
  | exact Val.isMaxTo_zero_i32 ‹_› (by rs_arith) (by rs_arith) (by rs_arith) ‹_›
  -- a premise that compares values of different constructors (another enum variant)
  | (simp only [Val.v_adt.injEq, Val.v_int.injEq, Val.v_cons.injEq, Num.s.injEq, reduceCtorEq,
      false_and, and_false, false_implies, true_implies, forall_const, and_self, implies_true]
     first | done | rs_arith | rs_closed)
  -- a post that names the returned value exactly (`r = u32 7`)
  | rfl
  -- a conjunction, one conjunct at a time
  | (refine ⟨?_, ?_⟩ <;> rs_post))

/-- A compact rendering of a term of the signature for debugging output: `Num`s as numbers,
literal `Bits` as `0b…`, constructors by their last name. -/
partial def showCompact (e : Expr) : MetaM String := do
  let e ← instantiateMVars e
  let rec num (e : Expr) (k : Nat) : Option Nat :=
    if e.isConstOf ``Num.z then some k
    else if e.isAppOfArity ``Num.s 1 then num e.appArg! (k + 1) else none
  let rec bits (e : Expr) (acc : String) : Option String :=
    if e.isConstOf ``Bits.bnil then some acc
    else if e.isAppOfArity ``Bits.bc 2 then
      let b := e.getArg! 0
      let c := if b.isConstOf ``Bit.k0 then "0" else if b.isConstOf ``Bit.k1 then "1" else "?"
      bits (e.getArg! 1) (c ++ acc)
    else none
  if let some n := num e 0 then return toString n
  if let some b := bits e "" then return s!"0b{b.length}"
  if e.isFVar then return toString (← e.fvarId!.getUserName).eraseMacroScopes
  let f := e.getAppFn
  let args := e.getAppArgs
  let hd ← match f with
    | .const n _ => pure (match n with | .str _ s => s | _ => toString n)
    | _ => pure s!"{(← ppExpr f).pretty.take 40}"
  if args.isEmpty then return hd
  let as ← args.mapM showCompact
  return s!"({hd} {" ".intercalate as.toList})"

/-! ### Loops (`Wp.loop`)

The invariant of a loop is the certificate's, framed: at the loop's head the state is the entry
state with the slots the body writes, and the borrow counter, replaced by fresh variables, and the
certificate's proposition holds of the arguments, the entry state and that state. The body then
runs on a state of concrete shape. -/

/-- The certificate's invariants of the function being proved, in pre-order, and its arguments. -/
structure LoopCtx where
  invs : Array Expr := #[]
  /-- The goals run on a fresh copy (`sealGoal`), with the copy: each original goal is assigned
  at the end (`unsealGoals`), from its copy's proof made an auxiliary theorem. -/
  seals : Option (IO.Ref (Array (MVarId × MVarId))) := none
  /-- Where each goal a step could not close came from (the rule, the certificate entry or the
  post) with its doc anchor under `rust/docs/proof.md`: the failure report names them. -/
  origins : Option (IO.Ref (Array (MVarId × String))) := none
  /-- Search (`lh_rs_wp candidates := …`): stop at the first goal a step cannot close. -/
  failFast : Bool := false
  /-- The time (`IO.monoMsNow`) after which no further statement is started. -/
  deadline : Option Nat := none

/-- Record that the goals `gs` were left by `what` (anchor `a` in `rust/docs/proof.md`). -/
def noteOrigin (c : LoopCtx) (gs : List MVarId) (what a : String) : IO Unit := do
  let some r := c.origins | return
  r.modify (· ++ (gs.map (·, s!"{what} (see rust/docs/proof.md#{a})")).toArray)

/-- The goal `new` continues `old`: it keeps `old`'s record. -/
def moveOrigin (c : LoopCtx) (old new : MVarId) : IO Unit := do
  let some r := c.origins | return
  if let some (_, o) := (← r.get).findRev? (·.1 == old) then r.modify (·.push (new, o))

/-- Whether the goal is `Good Q (o_fault k)`: a fault the proof must show unreachable. -/
def isFaultGoal (g : MVarId) : MetaM Bool := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  return ty.isAppOfArity ``Good 2 && (← instantiateMVars (ty.getArg! 1)).cleanupAnnotations.isAppOfArity ``Outcome.o_fault 1

/-- In a search, a goal no step closes ends the candidate: where it came from, and the goal. -/
def failFastOn (c : LoopCtx) (gs : List MVarId) : TacticM Unit := do
  unless c.failFast do return
  let some g := gs.head? | return
  g.withContext do
    let recs ← match c.origins with
      | some r => r.get
      | none => pure #[]
    let at_ := ((recs.findRev? (·.1 == g)).map (·.2)).getD "a goal"
    let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let e := if ty.isAppOfArity ``Good 2 then ty.getArg! 1 else ty
    let what := if ty.isAppOfArity ``Good 2 then "outcome" else "⊢"
    let s ← withOptions (fun o => o.setBool `pp.deepTerms false) do ppExpr (← instantiateMVars e)
    throwError "{at_}: {what} {(s.pretty.take 200).toString}"

/-- Run the rest of the proof of the main goal on a fresh copy, to be made an auxiliary theorem
by `unsealGoals`: the proof of a long run is otherwise one term of nested delayed assignments, which
`instantiateMVars` resolves in time quadratic in their depth. -/
def sealGoal (c : LoopCtx) : TacticM Unit := do
  let some r := c.seals | return
  let g ← getMainGoal
  let g' ← g.withContext do
    mkFreshExprSyntheticOpaqueMVar (← instantiateMVars (← g.getType)) (← g.getTag)
  r.modify (·.push (g, g'.mvarId!))
  replaceMainGoal [g'.mvarId!]

/-- Assign the goals `sealGoal` copied, the latest first: each from its copy's proof (instantiated, so
small once the later copies are theorems) as an auxiliary theorem over its local context. -/
def unsealGoals (r : IO.Ref (Array (MVarId × MVarId))) : TacticM Unit := do
  let mut aux := 0
  let mut kept := 0
  let mut skipped := 0
  for (g, g') in (← r.get).reverse do
    unless (← g'.isAssigned) && !(← g.isAssigned) do skipped := skipped + 1; continue
    let made ← g.withContext do
      let v ← instantiateMVars (mkMVar g')
      let ty ← instantiateMVars (← g.getType)
      if v.hasMVar || ty.hasMVar then
        if kept == 0 then
          let ms := (v.collectMVars {}).result
          let mut desc := #[]
          for m in ms.toList.take 5 do
            desc := desc.push s!"{m.name} {← m.isAssigned} {(← getDelayedMVarAssignment? m).isSome} : {(← ppExpr (← m.getType)).pretty.take 200}"
          mark s!"unseal: kept, type has mvar {ty.hasMVar}, value mvars {ms.size}: {desc}"
        g.assign (mkMVar g')
        pure false
      else
        g.assign (← mkAuxTheorem ty v)
        pure true
    if made then aux := aux + 1 else kept := kept + 1
  mark s!"unseal: {aux} theorems, {kept} kept, {skipped} skipped"

theorem good_loop_ok {I : St → Prop} {Q : Outcome → Prop} {τ : St} (h : I τ) :
    Good (onLoop I Q) (.o_ok τ) := .inr ⟨h, fun _ e => nomatch e⟩

theorem good_loop_cont {I : St → Prop} {Q : Outcome → Prop} {τ : St} (h : I τ) :
    Good (onLoop I Q) (.o_continue .z τ) := .inr ⟨h, fun _ e => nomatch e⟩

theorem good_loop_break {I : St → Prop} {Q : Outcome → Prop} {τ : St} (h : Good Q (.o_ok τ)) :
    Good (onLoop I Q) (.o_break .z τ) := by
  rcases h with h | ⟨h, _⟩
  · cases h
  · exact .inr ⟨h, fun _ e => nomatch e⟩

theorem good_loop_break_out {I : St → Prop} {Q : Outcome → Prop} {n : Num} {τ : St}
    (h : Good Q (.o_break n τ)) : Good (onLoop I Q) (.o_break (.s n) τ) := by
  rcases h with h | ⟨h, _⟩
  · cases h
  · exact .inr ⟨h, fun _ e => nomatch e⟩

theorem good_loop_cont_out {I : St → Prop} {Q : Outcome → Prop} {n : Num} {τ : St}
    (h : Good Q (.o_continue n τ)) : Good (onLoop I Q) (.o_continue (.s n) τ) := by
  rcases h with h | ⟨h, _⟩
  · cases h
  · exact .inr ⟨h, fun _ e => nomatch e⟩

theorem good_loop_env {I : St → Prop} {Q : Outcome → Prop} : Good (onLoop I Q) .o_env := .inl rfl

theorem good_loop_ret {I : St → Prop} {Q : Outcome → Prop} {st : St} (h : Good Q (.o_ret st)) :
    Good (onLoop I Q) (.o_ret st) := h

theorem good_loop_fault {I : St → Prop} {Q : Outcome → Prop} {k : Fault}
    (h : Good Q (.o_fault k)) : Good (onLoop I Q) (.o_fault k) := h

/-- A `Num` literal (`z`, `s …`) as a number. -/
partial def numNat? (e : Expr) : Option Nat :=
  if e.isConstOf ``Num.z then some 0
  else if e.isAppOfArity ``Num.s 1 then (numNat? e.appArg!).map (· + 1) else none

/-- The slot of the current frame a place writes into: its root local, through fields and
indices; `none` for a place under a dereference (it writes into another slot or frame). -/
partial def placeSlot? (p : Expr) : Option Nat :=
  if p.isAppOfArity ``Place.pl_local 1 then numNat? p.appArg!
  else if p.isAppOfArity ``Place.pl_field 3 then placeSlot? (p.getArg! 0)
  else if p.isAppOfArity ``Place.pl_index 2 then placeSlot? (p.getArg! 0)
  else none

/-- The slots of the current frame a statement writes (`assign`, `live`, `dead`, `drop`, a call's
destination); throws on a write under a dereference, which the framing does not cover. -/
partial def writtenSlots (s : Expr) : MetaM (Array Nat) := do
  let mut out : Array Nat := #[]
  let mut todo := [s]
  while !todo.isEmpty do
    let e := todo.head!
    todo := todo.tail!
    let place? : Option Expr :=
      if e.isAppOfArity ``Stmt.s_assign 2 then some (e.getArg! 0)
      else if e.isAppOfArity ``Stmt.s_drop 1 then some (e.getArg! 0)
      else if e.isAppOfArity ``Stmt.s_call 3 then some (e.getArg! 2)
      else if e.isAppOfArity ``Stmt.s_live 1 || e.isAppOfArity ``Stmt.s_dead 1 then
        some (mkApp (mkConst ``Place.pl_local) e.appArg!)
      else none
    if let some p := place? then
      let some k := placeSlot? p
        | throwError "lh_rs_wp: a loop's body writes under a dereference ({← ppExpr p}); \
            the loop rule frames only the current frame's slots"
      unless out.contains k do out := out.push k
    else
      todo := e.getAppArgs.toList ++ todo
  return out.qsort (· < ·)

/-- The elements of a list value `v_cons a (v_cons b … v_nil)`. -/
partial def vconsElems (e : Expr) : Option (Array Expr) :=
  if e.isConstOf ``Val.v_nil then some #[]
  else if e.isAppOfArity ``Val.v_cons 2 then (vconsElems (e.getArg! 1)).map (#[e.getArg! 0] ++ ·)
  else none

/-- The skeleton of a value at the loop's head: its constructors, with every bit, bit string and
number, and every variable not in `outer`, replaced by a hole (loose bound variable `i`, whose
type is `holes[i]`). -/
partial def skeleton (outer : LocalContext) (e : Expr) : StateT (Array Expr) MetaM Expr := do
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← inferType e)
  if ty.isConstOf ``Bits || ty.isConstOf ``Bit || ty.isConstOf ``Num
      || (e.isFVar && !outer.contains e.fvarId!) then
    let holes ← get
    set (holes.push ty)
    return .bvar holes.size
  if e.isApp then
    let args ← e.getAppArgs.mapM (skeleton outer)
    return mkAppN e.getAppFn args
  return e

/-- The shape of the state at the loop's head after an iteration: the skeletons of the written
slots (by slot), with the holes' types; the counter is a hole of its own. -/
structure HeadShape where
  slots : Array (Nat × Expr)
  holes : Array Expr

/-- The framed invariant of a loop entered in state `S` whose body writes slots `ws`:
`fun τ => (τ = S ∧ inv args S τ) ∨ ∃ h…, τ = S[ws ↦ shape(h), counter ↦ h] ∧ inv args S τ`, the
second disjunct only with a head shape. Returns the number of existentials. -/
def loopInv (inv args S : Expr) (shape : Option HeadShape) : MetaM (Expr × Nat) := do
  let S ← instantiateMVars S
  unless S.isAppOfArity ``St.st_mk 3 do
    throwError "lh_rs_wp: Wp.loop: the entry state has no concrete shape: {← showCompact S}"
  let frs := S.getArg! 0
  unless frs.isAppOfArity ``Frs.fr_cons 2 do
    throwError "lh_rs_wp: Wp.loop: the entry state has no current frame"
  let some elems := vconsElems (frs.getArg! 0)
    | throwError "lh_rs_wp: Wp.loop: the current frame is not a list of slots"
  let rest := frs.getArg! 1
  let tr := S.getArg! 2
  withLocalDeclD `τ (mkConst ``St) fun τ => do
    let left ← mkAppM ``And #[← mkEq τ S, mkApp3 inv args S τ]
    let some sh := shape | return (← mkLambdaFVars #[τ] left, 0)
    let decls : Array (Name × Expr) :=
      (sh.holes.mapIdx fun i t => (Name.mkSimple s!"h{i}", t)).push (`n, mkConst ``Num)
    withLocalDeclsDND decls fun xs => do
      let hs := xs.pop
      let mut es := elems
      for (k, sk) in sh.slots do
        if k < es.size then es := es.set! k (sk.instantiate hs)
      let vs := es.foldr (fun v acc => mkApp2 (mkConst ``Val.v_cons) v acc) (mkConst ``Val.v_nil)
      let st' := mkApp3 (mkConst ``St.st_mk) (mkApp2 (mkConst ``Frs.fr_cons) vs rest) xs.back! tr
      let mut ex ← mkAppM ``And #[← mkEq τ st', mkApp3 inv args S τ]
      for x in xs.reverse do
        ex ← mkAppM ``Exists #[← mkLambdaFVars #[x] ex]
      return (← mkLambdaFVars #[τ] (← mkAppM ``Or #[left, ex]), xs.size)

/-- Unfold a certificate's invariant applied to arguments and states, and its view helpers. -/
macro "rs_inv_unfold" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp only [LocalIs, St.loc, Val.nth, Option.some.injEq, Val.v_int.injEq, Val.v_bool.injEq,
    Val.v_adt.injEq, Val.v_cons.injEq, reduceCtorEq, true_and, and_true, and_self, false_or,
    or_false, exists_eq_left, exists_eq_left', exists_eq_right, exists_eq_right', exists_eq',
    exists_and_left, exists_and_right] $[$loc]?)

/-- Unfold the head of the goal (or of `h`) at default transparency: the certificate's invariant
and its `match` on the arguments. -/
elab "whnfD_goal" : tactic => liftMetaTactic fun g => do
  return [← g.replaceTargetDefEq (← whnf (← instantiateMVars (← g.getType)))]

/-- Instantiate the goal's (or `h`'s) metavariables and beta-reduce its head. -/
elab "rs_beta" : tactic => liftMetaTactic fun g => do
  return [← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).headBeta]

elab "rs_beta_at " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty := (← instantiateMVars d.type).headBeta
  liftMetaTactic fun g => return [← g.replaceLocalDeclDefEq d.fvarId ty]

elab "whnfD_at " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let ty ← whnf (← instantiateMVars d.type)
  liftMetaTactic fun g => return [← g.replaceLocalDeclDefEq d.fvarId ty]

/-- Split the hypotheses that are conjunctions, existentials or disjunctions, and substitute the
equations on variables they give. -/
partial def splitHyps : TacticM Unit := do
  let gs ← getGoals
  let mut out := []
  for g in gs do
    let next ← g.withContext do
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let ty ← whnfR (← instantiateMVars d.type)
        if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 || ty.isAppOfArity ``Or 2 then
          return some d.fvarId
      return none
    match next with
    | some h =>
      let subs ← g.cases h
      setGoals (subs.toList.map (·.mvarId))
      splitHyps
      out := out ++ (← getGoals)
    | none =>
      setGoals [g]
      evalTactic (← `(tactic| try subst_vars))
      out := out ++ (← getGoals)
  setGoals out

/-- The certificate's proposition, once the state is fixed: its view helpers, then arithmetic.
Leaves what it cannot close. -/
def finishInv : TacticM Unit := do
  evalTactic (← `(tactic| whnfD_goal))
  evalTactic (← `(tactic| try rs_inv_unfold))
  evalTactic (← `(tactic| try rs_inst))
  evalTactic (← `(tactic| try (repeat' apply And.intro)))
  -- a leaf no closer proves stays a goal, reported with the others
  let mut left := []
  for g in ← getGoals do
    setGoals [g]
    -- then the view helpers' steps: a partial sum one element further (the first time, after the
    -- empty sum); a largest element so far, on entry, kept, or replaced by the element read
    try evalTactic (← `(tactic| first | done | rfl | rs_arith | rs_closed | (rs_nth; first | done | rs_arith | rs_closed) | exact Val.sumTo_step ‹_› ‹_› (by rs_arith) (by rs_arith) | exact Val.sumTo_step0 ‹_› (by rs_arith) (by rs_arith) (by rs_arith) | exact Val.isMaxTo_one (by rs_arith) (by rs_arith) | exact Val.isMaxTo_keep ‹_› (by simp only [Val.eltI]; rs_nth; rs_arith) (by rs_arith) | exact Val.isMaxTo_new ‹_› (by simp only [Val.eltI]; rs_nth; rs_arith) (by rs_arith) (by rs_arith)))
    catch _ => pure ()
    left := left ++ (← getGoals)
  unless left.isEmpty do
    mark s!"finishInv: {left.length} leaves not closed"
    if let some f ← (IO.getEnv "LH_RS_GOAL" : IO _) then
      for g in left do
        g.withContext do
          let h ← IO.FS.Handle.mk f .append
          h.putStrLn "== invariant leaf not closed:"
          for d in (← getLCtx) do
            if d.isImplementationDetail then continue
            let ty ← instantiateMVars d.type
            if (← isProp ty) && ty.approxDepth.toNat < 30 then
              h.putStrLn s!"  {d.userName} : {(← ppExpr ty).pretty.take 300}"
          h.putStrLn s!"  ⊢ {(← ppExpr (← instantiateMVars (← g.getType))).pretty.take 1500}"
          h.flush
  setGoals left

/-- `∃ h… n, τ' = shape ∧ P`: the witnesses by unifying `τ'` with the shape; the goal `P`. -/
def introShape (g : MVarId) (nex : Nat) : MetaM MVarId := g.withContext do
  let mut g := g
  for _ in [0:nex] do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    unless ty.isAppOfArity ``Exists 2 do throwError "lh_rs_wp: Wp.loop: not the framed invariant"
    let w ← mkFreshExprMVar (ty.getArg! 0)
    let h ← mkFreshExprSyntheticOpaqueMVar ((ty.getArg! 1).beta #[w])
    g.assign (← mkAppOptM ``Exists.intro #[ty.getArg! 0, ty.getArg! 1, w, h])
    g := h.mvarId!
  let ty ← whnfR (← instantiateMVars (← g.getType))
  unless ty.isAppOfArity ``And 2 do throwError "lh_rs_wp: Wp.loop: not the framed invariant"
  let some (_, l, r) := (ty.getArg! 0).eq? | throwError "lh_rs_wp: Wp.loop: not the framed invariant"
  unless ← isDefEq l r do
    throwError "lh_rs_wp: Wp.loop: the state at the loop's head has another shape:\n{← showCompact l}\nframed:\n{← showCompact r}"
  let h ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 1)
  g.assign (← mkAppM ``And.intro #[← mkEqRefl l, h])
  return h.mvarId!

/-- Close the framed invariant at state `τ'`: the head shape when it fits (`nex` witnesses),
else the entry state; then the certificate's proposition. -/
def closeInv (nex : Nat) : TacticM Unit := do
  let g ← getMainGoal
  mark "closeInv: start"
  if nex == 0 then
    setGoals [g]
    evalTactic (← `(tactic| refine ⟨rfl, ?_⟩))
    finishInv
    return
  let saved ← saveState
  try
    let gr ← g.withContext do
      let ty ← whnfR (← instantiateMVars (← g.getType))
      let h ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 1)
      g.assign (← mkAppOptM ``Or.inr #[ty.getArg! 0, ty.getArg! 1, h])
      pure h.mvarId!
    setGoals [← introShape gr nex]
  catch e =>
    saved.restore
    setGoals [g]
    try evalTactic (← `(tactic| refine Or.inl ⟨rfl, ?_⟩))
    catch _ => throw e
  finishInv

/-- Apply `lem : … → Good (onLoop I Q) o` to the goal `Good (onLoop I Q) o` by building the term
from the goal's own `I`, `Q` and the outcome's arguments (`lem`'s implicits in that order, then
one premise): no unification against the goal, whose `Q` can be large. Returns the premise's
goal, or `none` for a lemma with no premise. -/
def applyLoopLemma (g : MVarId) (lem : Name) (oargs : Array Expr)
    (premise? : Expr → Expr → Option Expr) : MetaM (Option MVarId) := g.withContext do
  mark "apply: in"
  let rt := (← g.getType).cleanupAnnotations
  mark "apply: type"
  let ol ← instantiateMVars (rt.getArg! 0)
  unless ol.isAppOfArity ``onLoop 2 do
    mark s!"apply: not onLoop: {← showCompact ol}"
    throwError "lh_rs_wp: Wp.loop: not an onLoop outcome"
  let (I, Q) := (ol.getArg! 0, ol.getArg! 1)
  let f := mkAppN (mkConst lem) (#[I, Q] ++ oargs)
  let some pty := premise? I Q
    | g.assign f; return none
  mark "apply: premise"
  let h ← mkFreshExprSyntheticOpaqueMVar pty.headBeta
  mark "apply: mvar"
  g.assign (mkApp f h)
  mark "apply: assigned"
  return some h.mvarId!

/-- Refute the main goal's fault outcome: its hypotheses are contradictory. -/
def closeFault : TacticM Unit := do
  timed "cr fault" (evalTactic (← `(tactic| (exfalso; try rs_inv; try rs_inst; rs_arith))))
  unless (← getGoals).isEmpty do throwError "rs_close_ret: a fault is not refuted"

mutual
/-- Run plan `p` on the main goal `Wp F Γ s Q S`; return the goals left, each an outcome to be
judged by `Q` (`Good Q o`). -/
partial def runPlan (c : LoopCtx) (p : Plan) : TacticM (List MVarId) := do
  if let some d := c.deadline then
    if (← IO.monoMsNow) > d then throwError "the time budget ran out"
  match p with
  | .leaf r =>
    let gs ← runLeaf r
    noteOrigin c gs s!"rule Wp.{r}, a premise not closed" r
    unless c.failFast do return gs
    -- a fault is refuted from the hypotheses alone: at once, so a wrong candidate ends here
    let mut out := []
    for g in gs do
      if ← isFaultGoal g then
        setGoals [g]
        let ok ← (try closeFault; pure true catch _ => pure false)
        unless ok do failFastOn c [g]
      else out := out ++ [g]
    setGoals out
    return out
  | .seq a b =>
    timed "refine seq" (evalTactic (← `(tactic| refine Wp.seq _ ?_ (fun _ h => h))))
    let gs ← runPlan c a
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
        sealGoal c
      catch _ =>
        saved.restore
        out := out ++ [g]
        continue
      out := out ++ (← runPlan c b)
    setGoals out
    return out
  | .loop k body => tryCatchRuntimeEx (runLoop c k body) fun e => do
    mark s!"loop: FAILED {(← e.toMessageData.toString).take 2000}"
    throw e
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
      out := out ++ (← runCases c cases)
    setGoals out
    return out

/-- `Wp.loop` with the certificate's invariant `k`, framed (see `loopInv`). -/
partial def runLoop (c : LoopCtx) (k : Nat) (body : Plan) : TacticM (List MVarId) := do
    let some inv := c.invs[k]?
      | throwError "lh_rs_wp: loop {k} needs a certificate invariant (Wp.loop): \
          use `lh_rs_wp cert := c` with `c.invs` giving loop {k} (pre-order)"
    let g ← getMainGoal
    let (ge, gb, nex) ← g.withContext do
      let tgt ← instantiateMVars (← g.getType)
      unless tgt.isAppOfArity ``Wp 5 do throwError "lh_rs_wp: Wp.loop: the goal is not Wp"
      let B := (tgt.getArg! 2).appArg!
      let S := tgt.getArg! 4
      let some rq := tgt.find? (·.isAppOfArity ``retQ 2)
        | throwError "lh_rs_wp: Wp.loop: no specification in the goal"
      let ws ← writtenSlots B
      -- a dry run of the body from the entry state gives the shape of the state at its head
      let outer ← getLCtx
      let saved ← saveState
      let Q' := mkLambda `_ .default (mkConst ``Outcome) (mkConst ``True)
      let m ← mkFreshExprSyntheticOpaqueMVar (mkApp5 (mkConst ``Wp) (tgt.getArg! 0) (tgt.getArg! 1) B Q' S)
      let shape ← try
          setGoals [m.mvarId!]
          -- nothing sealed: the run is undone
          let rs ← timed "loop: dry run" (runPlan { c with seals := none } body)
          let mut found : Option HeadShape := none
          for r in rs do
            if found.isSome then break
            found ← r.withContext do
              let rt ← instantiateMVars (← r.getType)
              let o := if rt.isAppOfArity ``Good 2 then rt.getArg! 1 else rt
              let τ? := if o.isAppOfArity ``Outcome.o_ok 1 then some o.appArg!
                else if o.isAppOfArity ``Outcome.o_continue 2 && (o.getArg! 0).isConstOf ``Num.z then
                  some o.appArg! else none
              let some τ := τ? | return none
              let τ ← instantiateMVars τ
              unless τ.isAppOfArity ``St.st_mk 3 && (τ.getArg! 0).isAppOfArity ``Frs.fr_cons 2 do
                return none
              let some es := vconsElems ((τ.getArg! 0).getArg! 0) | return none
              let (slots, holes) ← (ws.filter (· < es.size) |>.mapM fun k => do
                  return (k, ← skeleton outer es[k]!)).run #[]
              return some { slots, holes }
          pure found
        catch _ => pure none
      saved.restore
      let (I, nex) ← loopInv inv (rq.getArg! 1) S shape
      if let some f ← (IO.getEnv "LH_RS_GOAL" : IO _) then
        let h ← IO.FS.Handle.mk f .append
        h.putStrLn s!"== loop {k}: writes {ws}; entry {← showCompact S}"
        if let some sh := shape then
          for (k, sk) in sh.slots do
            h.putStrLn s!"   head slot {k}: {← showCompact sk}"
        h.flush
      let gs ← g.apply (← mkConstWithFreshMVarLevels ``Wp.loop)
      let mut gEntry := none
      let mut gBody := none
      for g' in gs do
        let ty ← instantiateMVars (← g'.getType)
        if ty.isArrow && ty.bindingDomain!.isConstOf ``St && ty.bindingBody!.isProp then
          g'.assign I
        else if ty.isForall then gBody := some g'
        else gEntry := some g'
      let (some ge, some gb) := (gEntry, gBody)
        | throwError "lh_rs_wp: Wp.loop: unexpected premises"
      pure (ge, gb, nex)
    -- the invariant on entry
    setGoals [ge]
    evalTactic (← `(tactic| rs_beta))
    timed "loop: entry invariant" (closeInv nex)
    noteOrigin c (← getGoals) s!"rule Wp.loop, certificate entry invs[{k}] on entry" "loop"
    failFastOn c (← getGoals)
    let entryLeft ← getGoals
    -- the body, from a state of the frame's shape
    setGoals [gb]
    let pats : Array (TSyntax `rcasesPat) ← (Array.range (nex)).mapM fun i =>
      `(rcasesPat| $(mkIdent (Name.mkSimple s!"lv_{i}")):ident)
    evalTactic (← `(tactic| intro τ hI))
    evalTactic (← `(tactic| rs_beta_at hI))
    if nex == 0 then
      evalTactic (← `(tactic| obtain ⟨rfl, hc⟩ := hI))
    else
      evalTactic (← `(tactic| obtain ⟨rfl, hc⟩ | ⟨$pats,*, rfl, hc⟩ := hI))
    timed "loop: open invariant" do
      let gs ← getGoals
      let mut opened := []
      for g in gs do
        setGoals [g]
        evalTactic (← `(tactic| whnfD_at hc))
        evalTactic (← `(tactic| try rs_inv_unfold at hc))
        splitHyps
        opened := opened ++ (← getGoals)
      setGoals opened
    let mut out := entryLeft
    for g0 in ← getGoals do
      setGoals [g0]
      mark "loop: body branch"
      let rs ← runPlan c body
      mark s!"loop: body branch done, {rs.length} outcomes"
      for r0 in rs do
        let r := r0
        setGoals [r]
        mark "loop outcome: read"
        let rt := (← r.getType).cleanupAnnotations
        let o ← if rt.isAppOfArity ``Good 2 then instantiateMVars (rt.getArg! 1) else pure rt
        -- an outcome other than `o_ok` passes the body's sequences: `onOk M Q o` is `Q o`
        let r ← if rt.isAppOfArity ``Good 2 && !o.isAppOfArity ``Outcome.o_ok 1 then do
            let mut post ← instantiateMVars (rt.getArg! 0)
            let mut peeled := false
            while post.isAppOfArity ``onOk 2 do
              post ← instantiateMVars (post.getArg! 1)
              peeled := true
            if peeled then r.replaceTargetDefEq (mkApp2 (mkConst ``Good) post o) else pure r
          else pure r
        setGoals [r]
        mark s!"loop outcome {o.getAppFn.constName?}"
        let o := o.cleanupAnnotations
        if o.isAppOfArity ``Outcome.o_ok 1 || (o.isAppOfArity ``Outcome.o_continue 2 && (o.getArg! 0).isConstOf ``Num.z) then
          let lem := if o.isAppOfArity ``Outcome.o_ok 1 then ``good_loop_ok else ``good_loop_cont
          let τ := o.appArg!
          let some h ← applyLoopLemma r lem #[τ] (fun I _ => some (mkApp I τ)) | unreachable!
          mark "loop outcome: lemma applied"
          setGoals [h]
          timed "loop: preserved invariant" (closeInv nex)
          noteOrigin c (← getGoals) s!"rule Wp.loop, certificate entry invs[{k}] preserved by the body" "loop"
          failFastOn c (← getGoals)
          out := out ++ (← getGoals)
        else if o.isAppOfArity ``Outcome.o_break 2 && (o.getArg! 0).isConstOf ``Num.z then
          let τ := o.appArg!
          let some h ← applyLoopLemma r ``good_loop_break #[τ]
              (fun _ Q => some (mkApp2 (mkConst ``Good) Q (mkApp (mkConst ``Outcome.o_ok) τ))) | unreachable!
          mark "loop outcome: break done"
          out := out ++ [h]
        else if o.isConstOf ``Outcome.o_env then
          let _ ← applyLoopLemma r ``good_loop_env #[] (fun _ _ => none)
        else
          -- chosen by the outcome's constructor
          let good (o' : Expr) : Expr → Expr → Option Expr := fun _ Q => some (mkApp2 (mkConst ``Good) Q o')
          let h? ← if o.isAppOfArity ``Outcome.o_ret 1 then
              applyLoopLemma r ``good_loop_ret #[o.appArg!] (good o)
            else if o.isAppOfArity ``Outcome.o_fault 1 then
              applyLoopLemma r ``good_loop_fault #[o.appArg!] (good o)
            else if o.isAppOfArity ``Outcome.o_break 2 then
              let n := (o.getArg! 0).appArg!
              applyLoopLemma r ``good_loop_break_out #[n, o.getArg! 1]
                (good (mkApp2 (mkConst ``Outcome.o_break) n (o.getArg! 1)))
            else if o.isAppOfArity ``Outcome.o_continue 2 then
              let n := (o.getArg! 0).appArg!
              applyLoopLemma r ``good_loop_cont_out #[n, o.getArg! 1]
                (good (mkApp2 (mkConst ``Outcome.o_continue) n (o.getArg! 1)))
            else pure (some r)
          for h in h?.toList do moveOrigin c r0 h
          out := out ++ h?.toList
    setGoals out
    return out

/-- Run the plans of a switch's cases on the main goal `WpCases F Γ Cs V Q S`. -/
partial def runCases (c : LoopCtx) (ps : List Plan) : TacticM (List MVarId) := do
  match ps with
  | [] => throwError "lh_rs_wp: a switch with no cases"
  | [p] =>
    -- the default (`s_default`), or a last case followed by the default
    let saved ← saveState
    let isDefault ← try
        evalTactic (← `(tactic| refine WpCases.default ?_))
        pure true
      catch _ => saved.restore; pure false
    if isDefault then runPlan c p else runCase p []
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
      out := out ++ (← runPlan c p)
    setGoals [gm]
    evalTactic (← `(tactic| subst e))
    for g in ← rsSplit do
      setGoals [g]
      out := out ++ (← runCases c rest)
    return out
end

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
        try simp only [mutFinals, callerLocal, callerLocal.nth, List.length, List.range,
          List.range.loop, List.zip, List.zipWith, List.filterMap]
        rs_post)))

/-- `rs_close_ret`, step by step (each step timed under `LH_RS_TIMES`). -/
def closeRet : TacticM Unit := do
  -- `Good Q o` with `o` the environment outcome: by `Or.inl rfl`, decided on the syntax only
  let tgt := (← getMainTarget).cleanupAnnotations
  if tgt.isAppOfArity ``Good 2 && (← instantiateMVars (tgt.getArg! 1)).isConstOf ``Outcome.o_env then
    evalTactic (← `(tactic| exact Or.inl rfl))
    return
  -- a fault is never allowed: the run that reached it must be impossible, refuted by arithmetic
  if tgt.isAppOfArity ``Good 2 && (← instantiateMVars (tgt.getArg! 1)).isAppOfArity ``Outcome.o_fault 1 then
    closeFault
    return
  timed "cr refine" (evalTactic (← `(tactic| refine Or.inr ⟨?_, fun _ e => nomatch e⟩)))
  timed "cr onOk" (evalTactic (← `(tactic| try simp only [onOk])))
  evalTactic (← `(tactic| intro c hr))
  timed "cr rs_inv" (evalTactic (← `(tactic| rs_inv)))
  let mut gsC := []
  for g in ← getGoals do
    setGoals [g]
    contractAnswer
    gsC := gsC ++ (← getGoals)
  setGoals gsC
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
    evalTactic (← `(tactic| try rs_inst))
    if (← getGoals).isEmpty then continue
    unless ok do
      -- an outcome that is not a return must be unreachable: refuted by arithmetic
      evalTactic (← `(tactic| try (exfalso; rs_arith)))
      if (← getGoals).isEmpty then continue
      if let some f ← (IO.getEnv "LH_RS_GOAL" : IO _) then
        withMainContext do
          let h ← IO.FS.Handle.mk f .append
          h.putStrLn "== not a return:"
          for d in (← getLCtx) do
            if d.isImplementationDetail then continue
            let ty ← instantiateMVars d.type
            if (← isProp ty) && ty.approxDepth.toNat < 30 then
              h.putStrLn s!"  {d.userName} : {(← ppExpr ty).pretty.take 300}"
          h.putStrLn s!"  ⊢ {(← ppExpr (← instantiateMVars (← getMainTarget))).pretty.take 1500}"
          h.flush
      throwError "rs_close_ret: the outcome is not a return"
    timed "cr exists" (evalTactic (← `(tactic| with_reducible refine ⟨_, _, rfl, ?_⟩)))
    timed "cr whnfR" (evalTactic (← `(tactic| whnfR_goal)))
    timed "cr simp" (evalTactic (← `(tactic| try simp only [mutFinals, callerLocal, callerLocal.nth,
      List.length, List.range, List.range.loop, List.zip, List.zipWith, List.filterMap])))
    -- a post that is an equation of equal sides is closed by `simp`
    if (← getGoals).isEmpty then continue
    if (← IO.getEnv "LH_RS_TIMES").isSome then
      mark s!"post goal: {(← ppExpr (← instantiateMVars (← getMainTarget))).pretty.take 1500}"
    timed "cr rs_post" (evalTactic (← `(tactic| rs_post)))
    unless (← getGoals).isEmpty do throwError "rs_close_ret: post not closed"

/-- Prove `FnHolds ext F g spec`, with no contracts for callees, by the plan `p` for `g`'s body.
Throws with the goals left when the plan does not close. -/
def runFn (p : Plan) (c : LoopCtx := {}) : TacticM Unit := do
  let root ← getMainGoal
  let r ← IO.mkRef #[]
  let origins ← IO.mkRef #[]
  let c := { c with seals := some r, origins := some origins }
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
    for r in ← runPlan c p do
      setGoals [r]
      try timed "rs_close_ret" closeRet
      catch _ =>
        mark "close failed"; left := left ++ [r]
        -- a fault keeps its record, the rule whose statement may fault
        unless ← isFaultGoal r do
          noteOrigin c [r] "the outcome against the spec's post (rs_close_ret)" "post"
        failFastOn c [r]
  mark s!"left {left.length}"
  if left.isEmpty then
    timed "unseal" (unsealGoals r)
    if (← IO.getEnv "LH_RS_TIMES").isSome then
      let v ← timed "root instantiate" (instantiateMVars (mkMVar root))
      mark s!"root proof: size {v.approxDepth} depth, has mvar {v.hasMVar}"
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
      -- the latest record: a goal handed on is recorded again where it finally failed
      if let some (_, o) := (← origins.get).findRev? (·.1 == g) then
        lines := lines.push s!"  at: {o}"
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
    throwError m!"lh_rs_wp: {left.length} goal(s) left (not a claim that the function is incorrect):\n{MessageData.joinSep shown "\n\n"}"
  setGoals []

/-- `lh_rs_wp_plan p`: `runFn` with the plan `p`, a closed term of type `Plan`. -/
syntax (name := lhRsWpPlan) "lh_rs_wp_plan " term : tactic

@[tactic lhRsWpPlan] def evalLhRsWpPlan : Tactic := fun stx => do
  let e ← Term.elabTermEnsuringType stx[1] (mkConst ``Plan)
  let p ← unsafe evalExpr Plan (mkConst ``Plan) (← instantiateMVars e)
  withMainContext (runFn p)

end LambdaHoare.Rust.Proof
