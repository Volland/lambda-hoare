import Elpi

/-!
The host side of R2's translator (`cargo lh translate` runs it as `lake exe lh-rs translate`).

It loads `rust/elpi/lh_rs_syntax.elpi` (generated from the signature), the translator clauses
`rust/elpi/lh_rs_translate.elpi` and the crate as `j.*` terms (written by `cargo lh`), asks
`lh.rs.tr.table` for the crate's function table, and prints, per selected function, one JSON line:
the table in the signature's syntax (for `#lh_rs_run` and conformance), the same table as a Lean
term of the export, the function's id and argument count, or the refusals (`lh.rs.bad`) found.
UNTRUSTED: Lean elaborates the printed term against `Llbc.lean`, and conformance runs it.
-/

namespace LambdaHoare.Rust.Translate

open Elpi Elpi.Host Lean

/-- A constant of the generated syntax without its `llbc.` prefix. -/
def short (c : String) : String := (c.dropPrefix? "llbc.").map (·.toString) |>.getD c

/-- The term in the signature's syntax (`#lh_rs_run`, `fncall` goals). -/
partial def lpText : ResultTerm → String
  | .const c => short c
  | .app h args => "(" ++ " ".intercalate (short h :: (args.map lpText).toList) ++ ")"
  | .int i => toString i
  | .str s => s!"\"{s}\""
  | t => s!"{repr t}"

/-- The term as a Lean term of the export: every constructor in dot notation, its type known
from the position (the def's type, or the constructor argument it fills). -/
partial def leanText : ResultTerm → String
  | .const c => "." ++ short c
  | .app h args => "(." ++ " ".intercalate (short h :: (args.map leanText).toList) ++ ")"
  | t => s!"{repr t}"

/-- Every `lh.rs.bad Ctor Span` in a result: the refusals. -/
partial def bads : ResultTerm → Array (String × String)
  | .app "lh.rs.bad" #[.str c, .str sp] => #[(c, sp)]
  | .app _ args => args.foldl (fun acc a => acc ++ bads a) #[]
  | .list xs => xs.foldl (fun acc a => acc ++ bads a) #[]
  | _ => #[]

def jsonLine (fields : List (String × Json)) : String := (Json.mkObj fields).compress

/-- A unary numeral `llbc.s (… llbc.z)` as a number. -/
partial def natOf : ResultTerm → Option Nat
  | .const "llbc.z" => some 0
  | .app "llbc.s" #[n] => (natOf n).map (· + 1)
  | _ => none

/-- One entry of a function table: its id (`none` when the id itself was refused), the entry
without its tail, and its rebuild over a new tail. -/
structure Entry where
  id : Option Nat
  term : ResultTerm
  rebuild : ResultTerm → ResultTerm

/-- The entries of a table, in order; `none` if the table is not a list of entries. -/
partial def entries : ResultTerm → Option (Array Entry)
  | .const "llbc.ft_nil" => some #[]
  | .app "llbc.ft_body" #[g, n, s, r] =>
    (entries r).map (#[{ id := natOf g, term := s, rebuild := (.app "llbc.ft_body" #[g, n, s, ·]) }] ++ ·)
  | .app "llbc.ft_opaque" #[g, r] =>
    (entries r).map (#[{ id := natOf g, term := g, rebuild := (.app "llbc.ft_opaque" #[g, ·]) }] ++ ·)
  | .app "llbc.ft_builtin" #[g, b, r] =>
    (entries r).map (#[{ id := natOf g, term := b, rebuild := (.app "llbc.ft_builtin" #[g, b, ·]) }] ++ ·)
  | _ => none

/-- The ids a body calls (`s_call G …`). -/
partial def callees : ResultTerm → Array Nat
  | .app "llbc.s_call" #[g, os, d] => ((natOf g).toArray) ++ callees os ++ callees d
  | .app _ args => args.foldl (fun acc a => acc ++ callees a) #[]
  | _ => #[]

/-- The table of the functions `root` reaches, and the refusals among them. A table whose shape
is itself refused (a declaration Charon could not translate, with no id) refuses every function. -/
def reach (table : ResultTerm) (root : Nat) : Array (String × String) × ResultTerm := Id.run do
  let some es := entries table | return (bads table, table)
  if es.any (·.id.isNone) then return (bads table, table)
  let mut seen : Array Nat := #[]
  let mut todo := #[root]
  while h : todo.size > 0 do
    let g := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains g then continue
    seen := seen.push g
    for e in es do
      if e.id == some g then todo := todo ++ callees e.term
  let kept := es.filter fun e => e.id.any seen.contains
  let refused := kept.foldl (fun acc e => acc ++ bads e.term) #[]
  return (refused, kept.foldr (fun e r => e.rebuild r) (.const "llbc.ft_nil"))

/-- The first solution of a goal over the loaded program, or an error message. -/
def solve (p : CompiledProgram) (goal : String) (fuel : Nat) :
    Except String (Array (String × ResultTerm)) := do
  let q ← (parseGoal p goal fuel).mapError toString
  match runSlice q fuel with
  | .solution bs _ _ => return bs
  | .exhausted => throw s!"no solution: {goal.take 200}"
  | .paused _ => throw s!"out of fuel ({fuel} steps)"
  | .error e => throw s!"{e}"

def bind (bs : Array (String × ResultTerm)) (n : String) : Option ResultTerm :=
  (bs.find? (·.1 == n)).map (·.2)

/-- `lh-rs translate ELPI_DIR INPUT FN…`: one JSON line per function (all local functions when
none is named). Exit code 0 when every function translated, 1 when some were refused, 2 on an
error of the run itself. -/
def main (elpiDir input : String) (fns : List String) (fuel : Nat := 100000000) : IO UInt32 := do
  let syn ← IO.FS.readFile s!"{elpiDir}/lh_rs_syntax.elpi"
  let tr ← IO.FS.readFile s!"{elpiDir}/lh_rs_translate.elpi"
  let crate ← IO.FS.readFile input
  let p ← match loadUnits [("lh_rs_syntax.elpi", syn), ("lh_rs_translate.elpi", tr), (input, crate)] with
    | .ok p => pure p
    | .error e => IO.eprintln s!"loading the translator: {e}"; return 2
  let fns ← if fns.isEmpty then
      match solve p "lh.rs.in.crate C, lh.rs.local-fns C Ns" fuel with
      | .ok bs => match bind bs "Ns" with
        | some (.list xs) => pure (xs.toList.filterMap fun | .str s => some s | _ => none)
        | _ => IO.eprintln "no local functions"; return 2
      | .error e => IO.eprintln e; return 2
    else pure fns
  let table ← match solve p "lh.rs.in.crate C, lh.rs.tr.table C T" fuel with
    | .ok bs => pure (bind bs "T")
    | .error e => IO.eprintln s!"translating the function table: {e}"; return 2
  let some table := table | IO.eprintln "no table"; return 2
  let mut code : UInt32 := 0
  for f in fns do
    match solve p s!"lh.rs.in.crate C, lh.rs.fn-id C \"{f}\" Id A" fuel with
    | .error _ =>
      IO.println (jsonLine [("fn", f), ("ok", false), ("bad", Json.arr #[Json.mkObj
        [("ctor", "no such local function"), ("span", "?")]])])
      code := max code 1
    | .ok bs =>
      let id := match bind bs "Id" with | some (.int i) => i.toNat | _ => 0
      let ar := match bind bs "A" with | some (.int i) => i.toNat | _ => 0
      let (refused, table) := reach table id
      if refused.isEmpty then
        IO.println (jsonLine [("fn", f), ("ok", true), ("id", id), ("args", ar),
          ("table", lpText table), ("lean", leanText table)])
      else
        IO.println (jsonLine [("fn", f), ("ok", false), ("id", id),
          ("bad", Json.arr (refused.map fun (c, sp) => Json.mkObj [("ctor", c), ("span", sp)]))])
        code := max code 1
  return code

/-- `lh-rs spec ELPI_DIR INPUT FN…`: the Lean text of each function's `Spec`
(`rust/elpi/lh_rs_spec.elpi`), one JSON line per function. -/
def specMain (elpiDir input : String) (fns : List String) (fuel : Nat := 100000000) : IO UInt32 := do
  let units ← ["lh_rs_syntax.elpi", "lh_rs_translate.elpi", "lh_rs_spec.elpi"].mapM fun n => do
    return (n, ← IO.FS.readFile s!"{elpiDir}/{n}")
  let p ← match loadUnits (units ++ [(input, ← IO.FS.readFile input)]) with
    | .ok p => pure p
    | .error e => IO.eprintln s!"loading the spec translator: {e}"; return 2
  let mut code : UInt32 := 0
  for f in fns do
    match solve p s!"sp.spec \"{f}\" R" fuel with
    | .ok bs =>
      match bind bs "R" with
      | some (.app "sp.ok" #[.str pre, .str post]) =>
        IO.println (jsonLine [("fn", f), ("ok", true), ("pre", pre), ("post", post)])
      | some (.app "sp.err" #[.str m]) =>
        IO.println (jsonLine [("fn", f), ("ok", false), ("message", m)]); code := max code 1
      | _ => IO.println (jsonLine [("fn", f), ("ok", false), ("message", "no result")]); code := max code 1
    | .error e => IO.println (jsonLine [("fn", f), ("ok", false), ("message", e)]); code := max code 1
  return code

/-- Golden tests (`rust/tests/Translate/`): solve `goal` (binding `R`) over the translator and
spec clauses in `rust/elpi/`, and give `R` in the signature's syntax. -/
def golden (goal : String) (fuel : Nat := 1000000) : IO String := do
  let dir := if ← System.FilePath.pathExists "elpi/lh_rs_translate.elpi" then "elpi" else "rust/elpi"
  let units ← ["lh_rs_syntax.elpi", "lh_rs_translate.elpi", "lh_rs_spec.elpi"].mapM fun n => do
    return (n, ← IO.FS.readFile s!"{dir}/{n}")
  let p ← match loadUnits units with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"loading: {e}")
  match solve p goal fuel with
  | .ok bs => return ((bind bs "R").map lpText).getD "no R"
  | .error e => return e

end LambdaHoare.Rust.Translate
