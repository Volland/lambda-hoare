import Lean
import LHLConc.RG
import LHLConc.RG.Program

/-!
# Rely-guarantee certificates

An `RGCert` holds what `LHL.Conc.RG.ProgramProvable` quantifies over (the ghost type, the
contract table, rely, guarantee, the entry assertion) and the annotations `lh_rg` cannot
infer, each a function of the entry state `σ₀` (decisions#RG certificates as a λHoare Lean
structure):

* `threads`: two thread specs per `par` node, in pre-order (left, then right);
* `invs`: one loop invariant per `whileDo` node, in pre-order;
* `branches`: the branch preconditions of an `ite` node, by its pre-order index;
* `cuts`: the middle assertion of a `seq` node, by its pre-order index (a `seq` without one has
  it inferred from its second part);
* `ghosts`: the ghost move of a basic command, `atomic` or `await` node, by its pre-order index
  (none: the ghost stays);
* `hints`: lemmas the residual goals may use, by name;
* `uses`: a lemma proving a node's whole triple, by node index: `lh_rg` applies it there in
  place of the rule, and its premises go to the closer.

Nodes are numbered in pre-order over `CCmd`, the root `0`; `#lh_rg_nodes P` prints them.
A certificate is data: it proves nothing, and `lh_rg` reads it.
-/

namespace LambdaHoare.Conc

open LHL LHL.Conc LHL.Conc.RG

/-- One thread of a `par`: the four assertions of `Triple.par` for that side. -/
structure ThreadSpec (Gh : Type) where
  rely : Act Gh
  guar : Act Gh
  pre : GAssn Gh
  post : GAssn Gh

-- @tg: implements:: [[openspec:lh-conc#Rely-guarantee certificate]]
/-- A rely-guarantee certificate for one program (see the module doc). -/
structure RGCert where
  Gh : Type
  table : RGTable Gh
  rely : Act Gh
  guar : Act Gh
  pre : State → GAssn Gh
  init : State → Gh
  threads : State → List (ThreadSpec Gh) := fun _ => []
  invs : State → List (GAssn Gh) := fun _ => []
  branches : State → List (Nat × GAssn Gh × GAssn Gh) := fun _ => []
  cuts : State → List (Nat × GAssn Gh) := fun _ => []
  ghosts : State → List (Nat × (Gh → State → Gh)) := fun _ => []
  hints : List Lean.Name := []
  uses : List (Nat × Lean.Name) := []

namespace Cert

open Lean Meta Elab Tactic

/-- The elements of a list literal, after weak-head normalisation of its spine. -/
partial def listElems (e : Lean.Expr) : MetaM (List Lean.Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.cons, #[_, h, t]) => return h :: (← listElems t)
  | (``List.nil, _) => return []
  | _ => throwError "lh_rg: certificate list is not a literal: {e}"

/-- The fields of a structure value, after weak-head normalisation. -/
def ctorArgs (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let e ← whnf e
  let c := e.getAppFn.constName
  let args := e.getAppArgs
  match (← getEnv).find? c with
  | some (.ctorInfo ci) => return args.extract ci.numParams args.size
  | _ => throwError "lh_rg: expected a constructor application, got {e}"

/-- The natural number a literal denotes. -/
def natLit (e : Lean.Expr) : MetaM Nat := do
  let e ← whnf e
  match e.rawNatLit? with
  | some n => return n
  | none =>
    match (← instantiateMVars e).nat? with
    | some n => return n
    | none => throwError "lh_rg: expected a numeral, got {e}"

/-- The list `field σ₀` of the certificate `c`. -/
def fieldList (c : Name) (field : String) (σ₀ : Lean.Expr) : MetaM (List Lean.Expr) := do
  let e ← mkAppM (`LambdaHoare.Conc.RGCert ++ Name.mkSimple field) #[mkConst c]
  listElems (mkApp e σ₀)

/-- The entry of an indexed field (`cuts`, `ghosts`, `branches`) at node `i`, if any. -/
def indexed (c : Name) (field : String) (i : Nat) (σ₀ : Lean.Expr) : MetaM (Option Lean.Expr) := do
  for p in ← fieldList c field σ₀ do
    let args ← ctorArgs p
    if (← natLit args[0]!) == i then return some args[1]!
  return none

/-- `rg_ann% c field key σ₀`: one annotation of the certificate `c`:
    `cut i`, `ghost i`, `branch1 i`, `branch2 i`, `inv k` (the `k`-th loop), or
    `rely k`, `guar k`, `pre k`, `post k` (the `k`-th thread spec). -/
syntax (name := lhRgAnn) "rg_ann% " ident ident num term:max : term

/-- The annotation `field k` of the certificate `c` at the entry state `σ₀` (see `rg_ann%`). -/
def annValue (c : Name) (field : String) (k : Nat) (σ₀ : Lean.Expr) : MetaM Lean.Expr := do
  let v ← match field with
    | "cut" => indexed c "cuts" k σ₀
    | "ghost" => indexed c "ghosts" k σ₀
    | "branch1" | "branch2" => do
      match ← indexed c "branches" k σ₀ with
      | some p => let a ← ctorArgs p; pure (some (if field == "branch1" then a[0]! else a[1]!))
      | none => pure none
    | "inv" => pure (← fieldList c "invs" σ₀)[k]?
    | "trely" | "tguar" | "tpre" | "tpost" => do
      match (← fieldList c "threads" σ₀)[k]? with
      | some t =>
        let a ← ctorArgs t
        pure (some a[["trely", "tguar", "tpre", "tpost"].idxOf field]!)
      | none => pure none
    | "init" | "pre" | "rely" | "guar" | "table" | "Gh" =>
      let a ← ctorArgs (mkConst c)
      let v := a[["Gh", "table", "rely", "guar", "pre", "init"].idxOf field]!
      pure (some (if field == "init" || field == "pre" then mkApp v σ₀ else v))
    | _ => throwError "rg_ann%: unknown field {field}"
  let some v := v | throwError "lh_rg: the certificate {c} has no {field} for {k}"
  instantiateMVars (← Meta.transform v.headBeta (pre := fun e => pure (.continue e.headBeta)))

@[term_elab lhRgAnn] def elabRgAnn : Term.TermElab := fun stx _ => do
  let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let σ₀ ← Term.elabTerm stx[4] (some (mkConst ``LHL.State))
  annValue c stx[2].getId.toString (stx[3].isNatLit?.getD 0) σ₀

end Cert

end LambdaHoare.Conc
