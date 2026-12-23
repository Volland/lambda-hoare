import LambdaHoareRust.Proof.Opaque
import LambdaHoareRust.Translate
import LambdaHoareRust.Std.Vec
import LambdaHoareRust.Std.Option
import LambdaHoareRust.Std.Result
import LambdaHoareRust.Std.Int
import LambdaHoareRust.Std.Cmp

/-!
Tables of assumed contracts, for the `ext` of `FnHolds ext F g spec`. A contract enters a table only
with a proof that it is satisfiable, and enters a theorem only through `ext`: a hypothesis on the
trace, never an axiom.
-/

namespace LambdaHoare.Rust.Std
open LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof

/-- An assumed contract for function `fn`, with the proof that every call `pre` admits has an
allowed outcome. -/
structure ExtEntry where
  fn : Num
  contract : Contract
  sat : ∀ a, contract.pre a → ∃ r o, contract.post a r o

/-- The contracts of a table's functions; `none` for every other function. -/
-- @tg: implements:: [[openspec:rs-std-contracts#Contracts are satisfiable]]
-- @tg: implements:: [[openspec:rs-std-contracts#Contracts are hypotheses, never axioms]]
def ExtTable.ofList : List ExtEntry → ExtContract
  | .nil, _ => none
  | e :: es, g => if g = e.fn then some e.contract else ofList es g

open Lean Meta Elab Term

/-- The term `num n`, as a numeral of the signature. -/
def numE : Nat → Expr
  | 0 => mkConst ``Num.z
  | n + 1 => mkApp (mkConst ``Num.s) (numE n)

/-- The entry `fn ↦ c`: `c`'s satisfiability theorem is `<c>_sat`, applied to `c`'s arguments. -/
def mkEntry (fn : Nat) (c : Expr) : TermElabM Expr := do
  let c ← instantiateMVars c
  let some n := c.getAppFn.constName? | throwError "not a contract: {c}"
  let satN := n.appendAfter "_sat"
  unless (← getEnv).contains satN do
    throwError "contract {(n.replacePrefix `LambdaHoare.Rust.Std .anonymous)} has no _sat theorem"
  let e := mkApp3 (mkConst ``ExtEntry.mk) (numE fn) c (mkAppN (mkConst satN) c.getAppArgs)
  Meta.check e
  return e

def mkTable (es : List Expr) : MetaM Expr := do
  return mkApp (mkConst ``ExtTable.ofList) (← mkListLit (mkConst ``ExtEntry) es)

/-- `ext_table% [7 ↦ Std.Vec.push, …]`: the table with these contracts, by function number. Each
needs its theorem `<contract>_sat`. -/
syntax (name := extTable) "ext_table% " "[" (num " ↦ " term),* "]" : term

@[term_elab extTable] def elabExtTable : TermElab := fun stx _ => do
  let es ← stx[2].getSepArgs.toList.mapM fun e => do
    let c ← elabTermEnsuringType e[2] (mkConst ``Contract)
    synthesizeSyntheticMVarsNoPostponing
    mkEntry (e[0].isNatLit?.getD 0) c
  mkTable es

/-- The path mapping `rust/elpi/lh_rs_std.elpi`, asked `goal`. -/
def askMapping (goal : String) : IO (Option (Array (String × Elpi.Host.ResultTerm))) := do
  let dir := if ← System.FilePath.pathExists "elpi/lh_rs_std.elpi" then "elpi" else "rust/elpi"
  let src ← IO.FS.readFile s!"{dir}/lh_rs_std.elpi"
  match Elpi.Host.loadUnits [("lh_rs_std.elpi", src)] with
  | .error e => throw (IO.userError s!"loading {dir}/lh_rs_std.elpi: {e}")
  | .ok p => match Translate.solve p goal 100000 with
    | .ok bs => return some bs
    | .error e => if e.startsWith "no solution" then return none else throw (IO.userError e)

/-- A list of strings in ELPI's syntax. -/
def elpiStrings (l : List String) : String := s!"[{", ".intercalate (l.map (s!"\"{·}\""))}]"

/-- The strings of an ELPI list. -/
def stringsOf : Elpi.Host.ResultTerm → List String
  | .list xs => xs.toList.filterMap fun | .str s => some s | _ => none
  | _ => List.nil

/-- The contract `lh_rs_std.elpi` maps an opaque call to. -/
def contractOf (c : OpaqueCall) : TermElabM Expr := do
  let goal := s!"lh.rs.std.contract \"{c.path}\" {elpiStrings c.types} C As"
  let some bs ← askMapping goal | throwError (missingContract c)
  let some (.str n) := Translate.bind bs "C" | throwError (missingContract c)
  let args := ((Translate.bind bs "As").map stringsOf).getD List.nil
  let head := n.splitOn "." |>.foldl (fun n s => Name.str n s) `LambdaHoare.Rust.Std
  unless (← getEnv).contains head do
    throwError "rust/elpi/lh_rs_std.elpi maps {c.path} to {head}, which does not exist"
  return mkAppN (mkConst head) (args.map fun t => Lean.mkConst (``Ity ++ .mkSimple t)).toArray

/-- `std_ext% f.opaques`: the table of the contracts `rust/elpi/lh_rs_std.elpi` maps these calls to.
A call whose path has no clause is an error that names it. -/
syntax (name := stdExt) "std_ext% " term:max : term

-- @tg: implements:: [[openspec:rs-std-contracts#Path mapping]]
@[term_elab stdExt] def elabStdExt : TermElab := fun stx _ => do
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``OpaqueCall)
  let e ← elabTermEnsuringType stx[1] ty
  synthesizeSyntheticMVarsNoPostponing
  let mut seen : List Nat := List.nil
  let mut es : List Expr := List.nil
  for c in ← evalCalls (← instantiateMVars e) do
    if seen.contains c.id then continue
    seen := c.id :: seen
    es := (← mkEntry c.id (← contractOf c)) :: es
  mkTable es.reverse

end LambdaHoare.Rust.Std
