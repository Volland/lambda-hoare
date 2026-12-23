import LambdaHoareRust.Std.Ext

/-!
Commands about assumed contracts (R4):

* `#lh_rs_assumptions thm` prints the contracts in the `ext` of a theorem `FnHolds ext F g spec`,
  with their Rust paths and the pinned toolchain;
* `#lh_rs_check_events c "file"` checks events recorded from the real `std` against a contract.
-/

namespace LambdaHoare.Rust.Std
open LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof
open Lean Meta Elab Command Term

/-- The toolchain the contracts are checked on: the pinned Charon's (`rust/charon-version`). -/
def pinnedToolchain : IO String := do
  for p in ["charon-version", "rust/charon-version"] do
    if ← System.FilePath.pathExists p then
      return ((← IO.FS.readFile p).splitOn "\n")[1]?.getD "?" |>.trimAscii |>.toString
  throw (IO.userError "rust/charon-version not found (run from the repository or rust/)")

/-- The contracts of a table built by `ExtTable.ofList`, or `none` for another `ext`. -/
partial def tableContracts (ext : Expr) : MetaM (Option (List Expr)) := do
  let mut e ← instantiateMVars ext
  for _ in [0:8] do
    if e.isAppOf ``ExtTable.ofList then break
    match ← unfoldDefinition? e with
    | some e' => e := e'
    | none =>
      -- `fun _ => none`: no contract is assumed
      if e.isLambda && e.bindingBody!.isAppOf ``Option.none then return some List.nil
      return none
  unless e.getAppNumArgs ≥ 1 && e.isAppOf ``ExtTable.ofList do return none
  let mut l ← whnf (e.getArg! 0)
  let mut out := #[]
  while l.isAppOfArity ``List.cons 3 do
    let entry ← whnf (l.getArg! 1)
    unless entry.isAppOfArity ``ExtEntry.mk 3 do return none
    out := out.push (entry.getArg! 1)
    l ← whnf (l.getArg! 2)
  return some out.toList

/-- The Rust path `lh_rs_std.elpi` gives a contract. -/
def pathOf (c : Expr) : MetaM String := do
  let some n := c.getAppFn.constName? | throwError "not a contract of the library: {c}"
  let short := (n.replacePrefix `LambdaHoare.Rust.Std .anonymous).toString
  let args := c.getAppArgs.toList.map fun a => (a.constName?.map (·.getString!)).getD "_"
  match ← askMapping s!"lh.rs.std.contract P Ts \"{short}\" {elpiStrings args}" with
  | some bs => match Translate.bind bs "P" with
    | some (.str p) =>
      -- an integer method's path names its type: `core::num::<impl u32>::checked_add`
      return args.foldl (fun p t => (p.replace "<impl T>" s!"<impl {t}>").replace "::<T>" s!"::<{t}>") p
    | _ => return "no path in rust/elpi/lh_rs_std.elpi"
  | none => return "no path in rust/elpi/lh_rs_std.elpi"

-- @tg: implements:: [[openspec:rs-std-contracts#Assumption report]]
/-- `#lh_rs_assumptions thm`: the assumed contracts in the `ext` of `thm : FnHolds ext F g spec`. -/
elab "#lh_rs_assumptions " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let ty ← instantiateMVars (← getConstInfo n).type
  let ty ← whnfR ty
  unless ty.isAppOfArity ``FnHolds 4 do throwError "{n} is not a theorem FnHolds ext F g spec"
  let some cs ← tableContracts (ty.getArg! 0) |
    throwError "the ext of {n} is not a contract table (ext_table%, std_ext%)"
  if cs.isEmpty then logInfo "assumed: nothing"
  else
    let tc ← pinnedToolchain
    let rows ← cs.mapM fun c => do
      let shown := " ".intercalate ((toString (c.getAppFn.constName!)) ::
        c.getAppArgs.toList.map fun a => (a.constName?.map (·.getString!)).getD "_")
      return s!"assumed: {shown} ({← pathOf c}, rustc {tc})"
    logInfo ("\n".intercalate rows)

/-- A value of a recorded event: `{"u32": "7"}`, `{"adt": [1, […]]}`, `{"vec": […]}`, `{"mut": v}`,
a Boolean. An argument behind `&mut` is `{"mut": v}`; its loan number does not matter to a contract. -/
partial def valOf (j : Json) : Except String Val := do
  match j with
  | .bool b => return .v_bool (if b then .k1 else .k0)
  | .obj o =>
    let [(k, v)] := o.toList | throw s!"not a value: {j.compress}"
    match k with
    | "adt" =>
      let #[n, fs] ← v.getArr? | throw s!"not a variant: {v.compress}"
      return .v_adt ((← n.getNat?).repeat Num.s .z) (vlist (← (← fs.getArr?).toList.mapM valOf))
    | "vec" => return .v_array (vlist (← (← v.getArr?).toList.mapM valOf))
    | "mut" => return .v_mborrow .z (← valOf v)
    | t =>
      let some t := ityOf? t | throw s!"not a type: {t}"
      let some i := (← v.getStr?).toInt? | throw s!"not a number: {v.compress}"
      return int t i
  | _ => throw s!"not a value: {j.compress}"
where ityOf? : String → Option Ity
  | "u8" => some .u8 | "u16" => some .u16 | "u32" => some .u32 | "u64" => some .u64
  | "u128" => some .u128 | "usize" => some .usize | "i8" => some .i8 | "i16" => some .i16
  | "i32" => some .i32 | "i64" => some .i64 | "i128" => some .i128 | "isize" => some .isize
  | _ => none

/-- A recorded answer: a value, or `"panic"`. -/
def retOf : Json → Except String Ret
  | .str "panic" => return .r_panic
  | j => return .r_val (← valOf j)

/-- An event of a file: the arguments, the answer and the values behind `&mut` afterwards. -/
def eventOf (j : Json) : Except String (Val × Ret × Val) := do
  let vals (k : String) : Except String Val := do
    return vlist (← (← (← j.getObjVal? k).getArr?).toList.mapM valOf)
  return (← vals "args", ← retOf (← j.getObjVal? "ret"), ← vals "outs")

/-- The events of a file: `{"contract": …, "events": […]}`. -/
def eventsOf (path : String) : IO (Array Json) := do
  let path := if ← System.FilePath.pathExists path then path else s!"rust/{path}"
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  IO.ofExcept (do (← j.getObjVal? "events").getArr?)

unsafe def evalCheckImpl (e : Expr) : MetaM (Val → Ret → Val → Bool) := do
  let v := Lean.mkConst ``Val
  evalExpr (Val → Ret → Val → Bool)
    (← mkArrow v (← mkArrow (Lean.mkConst ``Ret) (← mkArrow v (Lean.mkConst ``Bool)))) e
@[implemented_by evalCheckImpl] opaque evalCheck (e : Expr) : MetaM (Val → Ret → Val → Bool)

/-- What checking a file of events found. -/
structure EventReport where
  total : Nat
  /-- Events whose call is inside `pre`, where the contract constrains the answer. -/
  inside : Nat
  bad : List (Nat × Json)

/-- Evaluate `check` on the events of `path`. An event counts as inside `pre` when `check` rejects
some wrong answer to the same call: a panic, which no contract allows inside `pre`. -/
def checkEvents (check : Val → Ret → Val → Bool) (path : String) : IO EventReport := do
  let es ← eventsOf path
  let mut out : EventReport := ⟨es.size, 0, List.nil⟩
  for h : i in [0:es.size] do
    let (a, r, o) ← IO.ofExcept (eventOf es[i])
    unless check a .r_panic .v_nil do out := { out with inside := out.inside + 1 }
    unless check a r o do out := { out with bad := out.bad ++ [(i, es[i])] }
  return out

-- @tg: implements:: [[openspec:rs-std-contracts#Conformance against real std]] {confidence: partial}
/-- `#lh_rs_check_events c "file"`: evaluate `c.check` on every recorded event. A failure means the
contract is wrong: the real `std` wins. No failure is evidence on these inputs, not a proof. -/
elab "#lh_rs_check_events " c:term:max path:str : command => liftTermElabM do
  let e ← elabTermEnsuringType c (Lean.mkConst ``Contract)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let some n := e.getAppFn.constName? | throwError "not a contract: {e}"
  let chk := n ++ `check
  unless (← getEnv).contains chk do throwError "contract {n} has no check"
  let check ← evalCheck (mkAppN (Lean.mkConst chk) e.getAppArgs)
  let r ← checkEvents check path.getString
  let short := (n.replacePrefix `LambdaHoare.Rust.Std `Std).toString
  if let (i, ev) :: _ := r.bad then
    throwError "std conformance: {short} fails on event #{i} {ev.compress} \
      ({r.bad.length} of {r.total} fail) — the real std wins; fix the contract"
  if r.inside == 0 then
    throwError "std conformance: {short}: no event is inside pre, so nothing was tested"
  logInfo m!"std conformance: {short}: {r.total} events pass, {r.inside} of them inside pre \
    (tested, not proved complete)"

end LambdaHoare.Rust.Std
