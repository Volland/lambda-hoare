import Elpi
import LambdaHoareRust.Run
import LambdaHoareRust.Proof.Tactic
import LambdaHoareRust.Proof.Opaque

/-!
`lh_rs_wp`: proves `FnHolds ext F g spec` by a plan from ELPI. The goal's function table is
printed in the signature's syntax, `rust/elpi/lh_rs_proof.elpi` (loaded after
`rust/elpi/lh_rs_sig.elpi`) answers `fnplan F g P`, and `Proof/Tactic.lean` runs `P`. ELPI chooses
the rules; Lean closes their premises; the kernel checks the term. Untrusted.
-/

namespace LambdaHoare.Rust.Proof
open Lean Meta Elab Tactic Elpi.Host

/-- A closed term of the signature's types, in the signature's syntax: constructor names without
their namespace. -/
partial def toLF (e : Expr) : MetaM String := do
  let e ← whnf e
  let f := e.getAppFn
  let some c := f.constName? | throwError "lh_rs_wp: not a closed term of the signature: {e}"
  let some (.ctorInfo ci) := (← getEnv).find? c |
    throwError "lh_rs_wp: not a constructor of the signature: {c}"
  let args := e.getAppArgs.extract ci.numParams e.getAppArgs.size
  let name := c.getString!
  if args.isEmpty then return name
  let parts ← args.mapM toLF
  return s!"({name} {" ".intercalate parts.toList})"

/-- The planner's source: `rust/elpi/lh_rs_proof.elpi`, from the `rust` directory or the root. -/
def plannerSource : IO String := do
  for p in ["elpi/lh_rs_proof.elpi", "rust/elpi/lh_rs_proof.elpi"] do
    if ← System.FilePath.pathExists p then return ← IO.FS.readFile p
  throw (IO.userError "rust/elpi/lh_rs_proof.elpi not found (run from the repository or rust/)")

/-- A rule name of the planner. -/
def ruleOf : ResultTerm → Except String String
  | .const c => if c.startsWith "r_" then .ok (c.drop 2).toString else .error s!"not a rule: {c}"
  | _ => .error "not a rule"

mutual
/-- The planner's answer as a `Plan`. -/
partial def planOf (t : ResultTerm) : Except String Plan :=
  match t with
  | .app "pl_leaf" #[r] => return .leaf (← ruleOf r)
  | .app "pl_seq" #[a, b] => return .seq (← planOf a) (← planOf b)
  | .app "pl_loop" #[k, b] =>
    match Run.natOf k with
    | some n => return .loop n (← planOf b)
    | none => .error "loop index"
  | .app "pl_switch" #[r, ps] => return .switch (← ruleOf r) (← plansOf ps)
  | _ => .error "not a plan"

/-- A list of plans. -/
partial def plansOf (t : ResultTerm) : Except String (List Plan) :=
  match t with
  | .const c => if c == "pl_nil" then .ok List.nil else .error "not a list of plans"
  | .app "pl_cons" #[p, ps] => return (← planOf p) :: (← plansOf ps)
  | _ => .error "not a list of plans"
end

/-- The number of `Wp.seq` assertions a plan leaves to unification. -/
def Plan.seqs : Plan → Nat
  | .leaf _ => 0
  | .seq a b => a.seqs + b.seqs + 1
  | .loop _ b => b.seqs
  | .switch _ ps => (ps.map Plan.seqs).sum

/-- Ask ELPI for the plan of function `g` in table `F` (both closed terms), the functions in
`contracted` having contracts. -/
def plan (F g : Expr) (contracted : List Nat := List.nil) : MetaM Plan := do
  let sig ← Run.sigSource
  let planner ← plannerSource
  let facts := contracted.map fun n => s!"hascontract_{n} : hascontract {Run.numLF n}."
  let src := sig ++ "\n" ++ planner ++ "\n" ++ "\n".intercalate facts ++ "\n"
  let lp ← match lfLoad "llbc" src with
    | .ok lp => pure lp
    | .error e => throwError "lh_rs_wp: loading the planner: {e}"
  let goal := s!"fnplan {← toLF F} {← toLF g} P"
  match ← lfSolveIO (fun _ _ => pure (.error "no host judgments")) lp goal 100000 with
  | .ok (some r) =>
    let some p := (r.bindings.find? (·.1 == "P")).map (·.2) | throwError "lh_rs_wp: no plan"
    match planOf p with
    | .ok p => return p
    | .error e => throwError "lh_rs_wp: bad plan: {e}"
  | .ok none => throwError "lh_rs_wp: no plan: the function has no body in the table, or a statement has no Wp rule"
  | .error e => throwError "lh_rs_wp: planner failed: {e}"

/-- `lh_rs_wp`: prove `FnHolds ext F g spec` by `Wp` rules ELPI chooses (see the module doc).
It reports the goals it cannot close; that is never a claim that the function is incorrect. -/
syntax (name := lhRsWp) "lh_rs_wp" (" cert" " := " term)? : tactic

/-- `lh_rs_wp candidates := c (depth := n) (time := s)`: with `c : RsCandidates`, try the
candidate annotations of the function being proved in order, backtracking after each failure: at
most `n` candidates (default 64) and `s` seconds (default 3600, checked at each statement). Each
candidate has its own `maxHeartbeats`. It reports where every candidate it tried failed. -/
syntax (name := lhRsWpSearch) "lh_rs_wp" " candidates" " := " term:max
  (" (" &"depth" " := " num ")")? (" (" &"time" " := " num ")")? : tactic

/-- The invariants of a certificate entry `c : FnAnn`, in pre-order, as terms. -/
def certInvs (c : Expr) : MetaM (Array Expr) := do
  let c ← whnf c
  unless c.isAppOfArity ``FnAnn.mk 2 do throwError "lh_rs_wp: the certificate is not a FnAnn value"
  let mut l ← whnf (c.getArg! 0)
  let mut out := #[]
  while l.isAppOfArity ``List.cons 3 do
    out := out.push (l.getArg! 1)
    l ← whnf (l.getArg! 2)
  return out

/-- A closed unary numeral's value. -/
partial def numVal? (e : Expr) : Option Nat :=
  if e.isConstOf ``Llbc.Num.z then some 0
  else if e.isAppOfArity ``Llbc.Num.s 1 then (numVal? e.appArg!).map (· + 1) else none

/-- The functions `s_call` statements in `e` call, by number. -/
partial def calledFns (e : Expr) : Array Nat :=
  let here := if e.isAppOfArity ``Llbc.Stmt.s_call 3 then (numVal? (e.getArg! 0)).toArray else #[]
  match e with
  | .app f a => here ++ calledFns f ++ calledFns a
  | _ => here

/-- The table's entries, by number: `some true` for an opaque function, `some false` for a body. -/
partial def tableEntries (F : Expr) (acc : Array (Nat × Bool × Expr) := #[]) :
    MetaM (Array (Nat × Bool × Expr)) := do
  let F ← whnf F
  if F.isAppOfArity ``Llbc.Fntable.ft_body 4 then
    let some n := numVal? (← instantiateMVars (F.getArg! 0)) | return acc
    tableEntries (F.getArg! 3) (acc.push (n, false, F.getArg! 2))
  else if F.isAppOfArity ``Llbc.Fntable.ft_opaque 2 then
    let some n := numVal? (← instantiateMVars (F.getArg! 0)) | return acc
    tableEntries (F.getArg! 1) (acc.push (n, true, F.getArg! 0))
  else return acc

/-- No rule proves a call of an opaque function without a contract in `ext`: the trace may answer
it with anything, a panic included. Fail before planning, naming the function. -/
def checkOpaqueContracts (ext F g : Expr) : MetaM Unit := do
  let entries ← tableEntries F
  let some gn := numVal? (← whnf g) | return
  let some (_, _, body) := entries.find? (fun (n, o, _) => n == gn && !o) | return
  for n in calledFns (← instantiateMVars body) do
    let some (_, _, num) := entries.find? (fun (m, o, _) => m == n && o) | continue
    let c ← whnf (mkApp ext num)
    if c.isAppOf ``Option.none then
      if let some call := (← recordedCalls F).find? (·.id == n) then throwError (missingContract call)
      throwError "lh_rs_wp: no contract in ext for opaque function {n}: rule Wp.call_rel has no case for its call, since a trace may answer it with a panic (see rust/docs/proof.md#opaque)"

-- @tg: implements:: [[openspec:rs-proof#lh_rs_wp tactic]]
@[tactic lhRsWp] def evalLhRsWp : Tactic := fun stx => withMainContext do
  let ty ← whnfR (← instantiateMVars (← getMainTarget))
  unless ty.isAppOfArity ``FnHolds 4 do throwError "lh_rs_wp: the goal is not FnHolds ext F g spec"
  let invs ← if stx[1].getNumArgs == 3 then do
      let e ← Term.elabTermEnsuringType stx[1][2] (mkConst ``FnAnn)
      Term.synthesizeSyntheticMVarsNoPostponing
      certInvs (← instantiateMVars e)
    else pure #[]
  checkOpaqueContracts (ty.getArg! 0) (ty.getArg! 1) (ty.getArg! 2)
  let p ← timed "plan" (plan (ty.getArg! 1) (ty.getArg! 2))
  -- no info trees for the many inner tactic steps: Lean instantiates every recorded goal when the
  -- command ends, which costs more than the proof on a long run
  -- and no error recovery: a failed step (a nested `by` included) throws, so an alternative that
  -- fails is never taken with `sorry` in its place
  withEnableInfoTree false (Tactic.withoutRecover (runFn p { invs }))

/-- The candidates for function `n` of `c : RsCandidates`, as terms. -/
def candidatesOf (c : Expr) (n : Nat) : MetaM (Array Expr) := do
  let mut l ← whnf c
  while l.isAppOfArity ``List.cons 3 do
    let e ← whnf (l.getArg! 1)
    if e.isAppOfArity ``Prod.mk 4 && (← whnf (e.getArg! 2)).rawNatLit? == some n
        || e.isAppOfArity ``Prod.mk 4 && (← getNatValue? (e.getArg! 2)) == some n then
      let mut cs ← whnf (e.getArg! 3)
      let mut out := #[]
      while cs.isAppOfArity ``List.cons 3 do
        out := out.push (cs.getArg! 1)
        cs ← whnf (cs.getArg! 2)
      return out
    l ← whnf (l.getArg! 2)
  return #[]

-- @tg: implements:: [[openspec:rs-proof#Certificate search]]
@[tactic lhRsWpSearch] def evalLhRsWpSearch : Tactic := fun stx => withMainContext do
  let ty ← whnfR (← instantiateMVars (← getMainTarget))
  unless ty.isAppOfArity ``FnHolds 4 do throwError "lh_rs_wp: the goal is not FnHolds ext F g spec"
  let e ← Term.elabTermEnsuringType stx[3] (mkConst ``RsCandidates)
  Term.synthesizeSyntheticMVarsNoPostponing
  let depth := if stx[4].getNumArgs == 0 then 64 else stx[4][3].toNat
  let time := if stx[5].getNumArgs == 0 then 3600 else stx[5][3].toNat
  let some g := numVal? (← whnf (ty.getArg! 2)) | throwError "lh_rs_wp: not a function number: {ty.getArg! 2}"
  let cands ← candidatesOf (← instantiateMVars e) g
  if cands.isEmpty then throwError "lh_rs_wp: no candidate certificate for function {g}"
  checkOpaqueContracts (ty.getArg! 0) (ty.getArg! 1) (ty.getArg! 2)
  let p ← timed "plan" (plan (ty.getArg! 1) (ty.getArg! 2))
  let deadline := (← IO.monoMsNow) + 1000 * time
  let saved ← saveState
  let mut failed : Array String := #[]
  for h : i in [0:min cands.size depth] do
    if (← IO.monoMsNow) > deadline then break
    let invs ← certInvs cands[i]!
    let err? ← tryCatchRuntimeEx
      (do withCurrHeartbeats (withEnableInfoTree false (Tactic.withoutRecover
            (runFn p { invs, failFast := true, deadline := some deadline })))
          pure none)
      (fun ex => do pure (some ((← ex.toMessageData.toString).take 600).toString))
    match err? with
    | none =>
      let before := "".intercalate (failed.toList.map (s!"\n  {·}"))
      logInfo m!"lh_rs_wp: candidate {i} succeeded ({i + 1} tried; depth budget {depth}, time {time} s){before}"
      return
    | some m =>
      saved.restore
      failed := failed.push s!"candidate {i} fails at {m}"
  let all := "".intercalate (failed.toList.map (s!"\n  {·}"))
  throwError "lh_rs_wp: no candidate certificate succeeded ({failed.size} of {cands.size} tried; depth budget {depth}, time {time} s); this is not a claim that the function is incorrect:{all}"

end LambdaHoare.Rust.Proof
