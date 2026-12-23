import Elpi

/-!
`#lh_rs_run`: run an LLBC image under the LF signature `rust/elpi/lh_rs_sig.elpi`, by ELPI search
over the same clauses that `Llbc.lean` exports. Untrusted: a run is evidence, not a proof; its
certificate comes from `lf_certify` (see `rust/tests/Semantics.lean`).

```
#lh_rs_run get.image get              -- the image's default arguments and entry state
#lh_rs_run spin.image spin [] (fuel := 1000)
```
-/

namespace LambdaHoare.Rust
open Lean Elab Command Elpi.Host

/-- An LLBC image: a function table in the signature's syntax, the functions' numbers, and a
default entry (arguments and state) to run a function on. -/
structure Image where
  table : String
  fns : List (String × Nat)
  args : String := "v_nil"
  entry : String := "(st_mk fr_nil z tr_nil)"

/-- A call of a function without a body in the image (`std`), as `cargo lh translate` records it:
the callee's number in the table, its Rust path with type parameters named, their types in this
instance, and the calling function with the call's place. For the path mapping and for messages;
no theorem depends on it. -/
structure OpaqueCall where
  id : Nat
  path : String
  types : List String := []
  caller : String
  span : String

namespace Run

/-- A unary numeral in the signature's syntax. -/
def numLF : Nat → String
  | 0 => "z"
  | n + 1 => s!"(s {numLF n})"

/-- The signature's source: the file `LH_RS_SIG` names (the conformance runner's mutation tests), or
`rust/elpi/lh_rs_sig.elpi` from the `rust` package directory or the repository root. -/
def sigSource : IO String := do
  if let some p ← IO.getEnv "LH_RS_SIG" then return ← IO.FS.readFile p
  for p in ["elpi/lh_rs_sig.elpi", "rust/elpi/lh_rs_sig.elpi"] do
    if ← System.FilePath.pathExists p then return ← IO.FS.readFile p
  throw (IO.userError "rust/elpi/lh_rs_sig.elpi not found (run from the repository or rust/)")

/-- Rules whose conclusion creates a fault or an environment outcome, and the Charon
constructor their header names, read from the signature's `% <rule> — <constructor>` lines. -/
def ruleInfo (src : String) : Std.HashSet String × Std.HashMap String String := Id.run do
  let mut origin : Std.HashSet String := {}
  let mut ctor : Std.HashMap String String := {}
  for ln in src.splitOn "\n" do
    if ln.startsWith "% " && (ln.splitOn " — ").length ≥ 2 then
      let parts := ln.splitOn " — "
      let names := ((parts[0]!.drop 2).toString.splitOn ", ").map String.trimAscii
      let c := (parts[1]!.splitOn " (")[0]!.trimAscii.toString
      if (c.splitOn "::").length ≥ 2 then
        for n in names do ctor := ctor.insert n.toString c
    else if !ln.startsWith "%" then
      match ln.splitOn " : " with
      | name :: rest =>
        let head := ((" : ".intercalate rest).splitOn " <- ")[0]!
        if (head.splitOn "f_stuck").length > 1 || (head.splitOn "(f_panic").length > 1 ||
            (head.splitOn "co_env").length > 1 || (head.splitOn "o_env").length > 1 then
          origin := origin.insert name.trimAscii.toString
      | [] => pure ()
  return (origin, ctor)

/-- The constants of a proof term, in pre-order. -/
partial def consts : ResultTerm → Array String → Array String
  | .const n, acc => acc.push n
  | .app h args, acc => args.foldl (fun a t => consts t a) (acc.push h)
  | .list items, acc => items.foldl (fun a t => consts t a) acc
  | _, acc => acc

/-- A unary numeral's value. -/
partial def natOf : ResultTerm → Option Nat
  | .const "z" => some 0
  | .app "s" #[n] => (natOf n).map (· + 1)
  | _ => none

/-- A bit string's unsigned value and width. -/
partial def bitsOf : ResultTerm → Option (Nat × Nat)
  | .const "bnil" => some (0, 0)
  | .app "bc" #[b, rest] => do
    let (v, w) ← bitsOf rest
    let d ← match b with | .const "k1" => some 1 | .const "k0" => some 0 | _ => none
    return (d + 2 * v, w + 1)
  | _ => none

/-- A list value's items. -/
partial def listOf : ResultTerm → Option (List ResultTerm)
  | .const "v_nil" => some []
  | .app "v_cons" #[h, t] => (listOf t).map (h :: ·)
  | _ => none

/-- A value, readably: integers in decimal (signed types as signed), lists as `[…]`. -/
partial def showVal : ResultTerm → String
  | .app "v_int" #[.const t, b] =>
    match bitsOf b with
    | some (v, w) =>
      let signed := t.startsWith "i"
      let n : Int := if signed && w > 0 && v ≥ 2 ^ (w - 1) then (v : Int) - 2 ^ w else v
      s!"v_int {t} {n}"
    | none => "v_int ?"
  | .app "v_bool" #[.const "k1"] => "v_bool true"
  | .app "v_bool" #[.const "k0"] => "v_bool false"
  | .app "v_adt" #[n, fs] => s!"v_adt {(natOf n).getD 0} {showVal fs}"
  | .app "v_array" #[es] => s!"v_array {showVal es}"
  | t@(.app "v_cons" _) | t@(.const "v_nil") =>
    match listOf t with
    | some xs => "[" ++ ", ".intercalate (xs.map showVal) ++ "]"
    | none => "?"
  | .app h args => s!"({h} " ++ " ".intercalate (args.toList.map showVal) ++ ")"
  | .const c => c
  | _ => "?"

/-- The outcome of a run, as `#lh_rs_run` prints it, with the rule that produced a fault or an
environment outcome (`Run.ruleInfo` gives the Charon constructor each rule mirrors). -/
def report (src : String) (r : LFResult) : String :=
  let (origin, _) := ruleInfo src
  let rules := (consts r.proof #[]).filter origin.contains
  let rule := rules.back?.getD "?"
  let where_ := s!"rule {rule}"
  let c : Option ResultTerm := (r.bindings.find? (·.1 == "C")).map (·.2)
  match c with
  | some (.app "co_ret" #[_, v]) => s!"returned {showVal v}"
  | some (.app "co_fault" #[.app "f_panic" #[.const k]]) => s!"panicked {k} ({where_})"
  | some (.app "co_fault" #[.const "f_stuck"]) => s!"stuck ({where_})"
  | some (.const "co_env") => s!"environment did not answer ({where_})"
  | _ => "no result"

/-- The innermost frame's locals of a state, readably. -/
def frameOf : ResultTerm → String
  | .app "st_mk" #[.app "fr_cons" #[fr, _], _, _] => showVal fr
  | _ => "[]"

/-- Run `fncall` goals (one per line of `rust/.lake/lh-batch.in`, as `TABLE\tG\tARGS\tENTRY`) with
one load of the signature, and write one outcome per line to `rust/.lake/lh-batch.out`: the
`#lh_rs_run` report, followed for a return by ` | caller <locals of the caller's frame>`.
Used by the conformance runner (rust/tests/conformance/run.py). -/
def batch (fuel : Nat := 1000000) (input : String := ".lake/lh-batch.in")
    (output : String := ".lake/lh-batch.out") : IO Unit := do
  let src ← sigSource
  let lp ← match lfLoad "llbc" src with
    | .ok lp => pure lp
    | .error e => throw (IO.userError s!"loading the signature: {e}")
  let input ← IO.FS.readFile input
  let h ← IO.FS.Handle.mk output .write
  for ln in input.splitOn "\n" do
    match ln.splitOn "\t" with
    | [table, g, args, entry] =>
      let goal := s!"fncall {table} {g} {args} {entry} C"
      let line ← match ← lfSolveIO (fun _ _ => pure (.error "no host judgments")) lp goal fuel with
        | .error (.engine .outOfFuel) => pure s!"out of fuel after {fuel} steps"
        | .error e => pure s!"error {e}"
        | .ok none => pure "no derivation"
        | .ok (some r) =>
          let rep := report src r
          let c : Option ResultTerm := (r.bindings.find? (·.1 == "C")).map (·.2)
          match c with
          | some (.app "co_ret" #[st, _]) => pure s!"{rep} | caller {frameOf st}"
          | _ => pure rep
      h.putStrLn line
      h.flush
    | _ => pure ()

end Run

/-- `#lh_rs_run img f [] (fuel := n)`: run function `f` of image `img` and print its outcome. -/
syntax (name := lhRsRun) "#lh_rs_run " ident ident (" []")? (" (" &"fuel" " := " num ")")? : command

private unsafe def evalImageUnsafe (n : Name) : CommandElabM Image := do
  match (← getEnv).evalConstCheck Image (← getOptions) ``Image n with
  | .ok v => pure v
  | .error e => throwError e

@[implemented_by evalImageUnsafe] private opaque evalImage (n : Name) : CommandElabM Image

-- @tg: implements:: [[openspec:rs-conformance#Interpreter over the signature]]
@[command_elab lhRsRun] def elabLhRsRun : CommandElab := fun stx => do
  let imgName ← liftCoreM (realizeGlobalConstNoOverload stx[1])
  let img ← evalImage imgName
  let fname := stx[2].getId.toString
  let some id := img.fns.lookup fname | throwErrorAt stx[2] "the image has no function {fname}"
  let args := if stx[3].isNone then img.args else "v_nil"
  let fuel := if stx[4].isNone then 1000000 else stx[4][3].isNatLit?.getD 1000000
  let src ← Run.sigSource
  let lp ← match lfLoad "llbc" src with
    | .ok lp => pure lp
    | .error e => throwError "loading the signature: {e}"
  let goal := s!"fncall {img.table} {Run.numLF id} {args} {img.entry} C"
  match ← lfSolveIO (fun _ _ => pure (.error "no host judgments")) lp goal fuel with
  | .error (.engine .outOfFuel) =>
    logInfo s!"out of fuel after {fuel} steps (domain: 1 input, fuel {fuel}); this is not a claim of divergence or safety"
  | .error e => throwError "run failed: {e}"
  | .ok none => logInfo "no derivation: the image reaches a state the signature has no rule for"
  | .ok (some r) => logInfo (Run.report src r)

end LambdaHoare.Rust
