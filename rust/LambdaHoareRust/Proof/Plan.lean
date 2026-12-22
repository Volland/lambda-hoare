import Elpi
import LambdaHoareRust.Run
import LambdaHoareRust.Proof.Tactic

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

-- @tg: implements:: [[openspec:rs-proof#lh_rs_wp tactic]]
@[tactic lhRsWp] def evalLhRsWp : Tactic := fun stx => withMainContext do
  let ty ← whnfR (← instantiateMVars (← getMainTarget))
  unless ty.isAppOfArity ``FnHolds 4 do throwError "lh_rs_wp: the goal is not FnHolds ext F g spec"
  let invs ← if stx[1].getNumArgs == 3 then do
      let e ← Term.elabTermEnsuringType stx[1][2] (mkConst ``FnAnn)
      Term.synthesizeSyntheticMVarsNoPostponing
      certInvs (← instantiateMVars e)
    else pure #[]
  let p ← timed "plan" (plan (ty.getArg! 1) (ty.getArg! 2))
  -- no info trees for the many inner tactic steps: Lean instantiates every recorded goal when the
  -- command ends, which costs more than the proof on a long run
  -- and no error recovery: a failed step (a nested `by` included) throws, so an alternative that
  -- fails is never taken with `sorry` in its place
  withEnableInfoTree false (Tactic.withoutRecover (runFn p { invs }))

end LambdaHoare.Rust.Proof
