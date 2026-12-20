import LambdaHoare.ArmCheck
import LHL.Vcgen.Vcgen

/-!
# Certificates: LHL `Annots` values read for the proof layer

A certificate is a value of LHL's `LHL.Vcgen.Annots` (`LHL/Vcgen/Vcgen.lean:232`): per procedure
a `ProcAnn` with a contract `spec`, loop invariants `invs` (two-state, `Inv := State → State →
Prop`), cuts and the arity flag.  The proof layer reads it in Lean, before ELPI runs:

* the constant must have type `LHL.Vcgen.Annots`;
* the first entry for a name wins (`LHL.Vcgen.findAnn`);
* a `some` cut is refused: λHoare infers every intermediate assertion;
* `arity := false` is refused: `specContracts` always adds the arity check;
* every invariant and contract is delta-reduced until it mentions only constants of the method's
  arm scope (and the program and spec under test), so no certificate constant reaches the proof
  term; content that does not reduce that far (an `opaque` definition) is refused.
-/

namespace LambdaHoare.Cert

open Lean Meta Elab

-- @tg: implements:: [[openspec:lh-certificates#Certificates are LHL Annots values]]
-- @tg: implements:: [[openspec:lh-certificates#Certificates hold no cuts]]

/-- One procedure's entry. -/
structure ProcCert where
  name : String
  /-- The contract, inlined. -/
  spec : Expr
  /-- `returning`, `void` or `general`: the shape LHL's derived call rules need. -/
  kind : String
  /-- For `returning`/`void` contracts, the precondition and postcondition functions. -/
  pre? : Option Expr := none
  post? : Option Expr := none
  /-- The loop invariants, inlined, in pre-order. -/
  invs : Array Expr := #[]
  /-- The certificate's own expressions, for the audit. -/
  rawInvs : Array Expr := #[]

structure Cert where
  name : String
  procs : Array ProcCert := #[]

def Cert.find? (c : Cert) (p : String) : Option ProcCert := c.procs.find? (·.name == p)

/-- The elements of a list literal (after `whnf`). -/
partial def listElems (e : Expr) : MetaM (Array Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.cons, #[_, h, t]) => return #[h] ++ (← listElems t)
  | (``List.nil, #[_]) => return #[]
  | _ => throwError "lh: expected a list literal, got {e}"

def strOf (e : Expr) : MetaM String := do
  match ← whnf e with
  | .lit (.strVal s) => return s
  | e' => match ← evalStrLit? e' with
    | some s => return s
    | none => throwError "lh: expected a string literal, got {e}"
where evalStrLit? (e : Expr) : MetaM (Option String) := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then return none
  try return some (← unsafe evalExpr String (mkConst ``String) e) catch _ => return none

/-- The constants an inlined expression may keep: those of the arm scope's modules, and the
    constants of the statement (the program and spec under test). -/
def allowedConst (env : Environment) (mods : NameSet) (stmt : NameSet) (n : Name) : Bool :=
  stmt.contains n ||
  match ArmCheck.homeOf env n with
  | some m => mods.contains m
  | none => false

-- @tg: implements:: [[openspec:lh-certificates#Certificate content is inlined into proof terms]]
/-- Delta-reduce every constant outside `mods`, then beta-reduce; fail naming a constant that
    does not reduce. -/
partial def inline (mods stmt : NameSet) (e : Expr) (what : String) (arm : String := "") :
    MetaM Expr := do
  let env ← getEnv
  let mut e := e
  for _ in [0:64] do
    let bad := e.getUsedConstants.filter (!allowedConst env mods stmt ·)
    if bad.isEmpty then return (← Core.betaReduce e)
    let e' ← deltaExpand e (fun n => bad.contains n)
    if e' == e then
      throwError "{what} mentions {bad[0]!}, which does not reduce into the {arm} arm scope"
    e := e'
  throwError "{what}: inlining does not terminate"

-- @tg: implements:: [[openspec:lh-certificates#Contracts from the certificate]]
/-- Read a certificate given as an `Annots` expression, named `label` in errors. -/
def readExpr (annotsE : Expr) (label : String) (tactic : String) (arm : String) (stmt : Expr) :
    MetaM Cert := do
  let env ← getEnv
  let a ← ArmCheck.readArm arm
  let mods := ArmCheck.importClosure env [a.scope]
  -- the statement's constants and the definitions they use: the program and spec under test
  let mut stmtC : NameSet := {}
  let mut todo := stmt.getUsedConstants.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if stmtC.contains n then continue
    stmtC := stmtC.insert n
    if let some ci := env.find? n then
      if let some v := ci.value? then
        unless mods.contains ((ArmCheck.homeOf env n).getD .anonymous) do
          todo := v.getUsedConstants.toList ++ todo
  let mut out : Cert := { name := label }
  for entry in ← listElems annotsE do
    let entry ← whnf entry
    let (``Prod.mk, #[_, _, pn, ann]) := entry.getAppFnArgs
      | throwError "{tactic}: bad certificate entry {entry}"
    let pn ← whnf pn
    let (``LHL.PName.mk, #[s]) := pn.getAppFnArgs | throwError "{tactic}: bad procedure name {pn}"
    let name ← strOf s
    if (out.find? name).isSome then continue  -- `findAnn`: the first entry wins
    let ann ← whnf ann
    let (``LHL.Vcgen.ProcAnn.mk, #[spec, invs, cuts, arity]) := ann.getAppFnArgs
      | throwError "{tactic}: bad annotation for {name}: {ann}"
    let here := s!"{label}.{name}"
    let mut k : Nat := 0
    for cut in ← listElems cuts do
      match (← whnf cut).getAppFnArgs with
      | (``Option.none, _) => pure ()
      | _ => throwError "{tactic}: {here}.cuts[{k}] is a cut; λHoare certificates hold no intermediate assertion (docs/proof-layer.md#cuts)"
      k := k + 1
    unless (← whnf arity).isConstOf ``Bool.true do
      throwError "{tactic}: {here}.arity is false; λHoare contracts always carry the arity check (docs/proof-layer.md#contracts)"
    let rawInvs ← listElems invs
    let mut inl := #[]
    let mut i : Nat := 0
    for inv in rawInvs do
      inl := inl.push (← inline mods stmtC inv s!"{tactic}: certificate entry {here}.invs[{i}]" arm)
      i := i + 1
    let spec' ← inline mods stmtC spec s!"{tactic}: certificate entry {here}.spec" arm
    let (kind, pre?, post?) := match spec'.getAppFnArgs with
      | (``LHL.Contract.returning, #[p, q]) => ("returning", some p, some q)
      | (``LHL.Contract.void, #[p, q]) => ("void", some p, some q)
      | _ => ("general", none, none)
    let pc : ProcCert := { name, spec := spec', kind, pre?, post?, invs := inl, rawInvs }
    out := { out with procs := out.procs.push pc }
  return out

/-- Read the certificate constant `c` for the arm `arm`. -/
def read (c : Name) (tactic : String) (arm : String) (stmt : Expr) (shown : Name := c) :
    MetaM Cert := do
  let env ← getEnv
  let some ci := env.find? c | throwError "{tactic}: unknown certificate {shown}"
  let annots := mkConst ``LHL.Vcgen.Annots
  unless ← isDefEq ci.type annots do
    let ty ← withOptions (pp.fullNames.set · true) (ppExpr ci.type)
    throwError "{tactic}: cert {shown} has type {ty}, expected LHL.Vcgen.Annots"
  readExpr (mkConst c) shown.toString tactic arm stmt

/-- The contract list of the certificate (every entry but `main`'s), as a Lean term. -/
def specsExpr (c : Cert) (main : String) : MetaM Expr := do
  let pnTy := mkConst ``LHL.PName
  let ctTy := mkConst ``LHL.Contract
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) pnTy ctTy
  let mut l := mkApp (mkConst ``List.nil [0]) pairTy
  for p in c.procs.reverse do
    if p.name == main then continue
    let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) pnTy ctTy
      (mkApp (mkConst ``LHL.PName.mk) (mkStrLit p.name)) p.spec
    l := mkApp3 (mkConst ``List.cons [0]) pairTy pair l
  return l

end LambdaHoare.Cert
