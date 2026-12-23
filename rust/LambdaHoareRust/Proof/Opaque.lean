import LambdaHoareRust.Run

/-!
The opaque calls `cargo lh translate` records next to an image, read back for error messages
(`lh_rs_wp`) and for the path mapping to assumed contracts (`Std/Ext.lean`).
-/

namespace LambdaHoare.Rust.Proof
open Lean Meta

/-- The message for an opaque call without a contract. -/
def missingContract (c : OpaqueCall) : MessageData :=
  m!"no assumed contract for {c.path} (called in {c.caller} at {c.span}); add one to \
    rust/LambdaHoareRust/Std/ — see rust/docs/std.md#adding"

/-- The value of a closed `List OpaqueCall`. -/
unsafe def evalCallsImpl (e : Expr) : MetaM (List OpaqueCall) :=
  evalExpr (List OpaqueCall) (mkApp (mkConst ``List [.zero]) (mkConst ``OpaqueCall)) e
@[implemented_by evalCallsImpl] opaque evalCalls (e : Expr) : MetaM (List OpaqueCall)

/-- The recorded opaque calls of the table `f.table`: the value of `f.opaques`, if there is one. -/
def recordedCalls (F : Expr) : MetaM (List OpaqueCall) := do
  let some (.str p "table") := F.getAppFn.constName? | return List.nil
  let n := .str p "opaques"
  if (← getEnv).contains n then evalCalls (mkConst n) else return List.nil

end LambdaHoare.Rust.Proof
