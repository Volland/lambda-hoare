-- @tg: implements:: [[openspec:lh-workspace#Reflection route for LHL types]]
import LHL
import Elpi

/-!
S2, first half: does `deriving instance Elpi for` work on LHL's types (declared in another
package)? It does for the name structures, but the derived ELPI constants are the short
constructor names, which collide with ELPI builtins (`div`, `not`) and with each other across
LHL types (`IntBinOp.add`/`BvBinOp.add`, `IntUnOp.neg`/`BvUnOp.neg`). The decision is
therefore "reflect by hand" in `elpi/lh_reflect.elpi`, with type-prefixed constructors
(`elpi/lh_ast.elpi`). The errors below are the evidence and stay pinned.
-/

open Elpi Lean

deriving instance Elpi for LHL.Var, LHL.GVar, LHL.GAVar, LHL.PName

/--
info: kind var type.
type var.mk string -> var.
kind gVar type.
type gVar.mk string -> gVar.
kind gAVar type.
type gAVar.mk string -> gAVar.
kind pName type.
type pName.mk string -> pName.
-/
#guard_msgs in
#eval show CoreM Unit from do
  for s in derivedSignatures (← getEnv) do IO.println s

-- @tg: verifies:: [[openspec:lh-workspace#Reflection route for LHL types#Constructor names stay distinct]]
/-- error: deriving Elpi: the ELPI constant div already exists -/
#guard_msgs in
deriving instance Elpi for LHL.IntBinOp

/-- error: deriving Elpi: the ELPI constant not already exists -/
#guard_msgs in
deriving instance Elpi for LHL.BvUnOp

deriving instance Elpi for LHL.IntUnOp

/-- error: deriving Elpi: the ELPI constant neg already exists -/
#guard_msgs in
deriving instance Elpi for LHL.BvUnOp

/-- error: deriving Elpi: the ELPI constant eq already exists -/
#guard_msgs in
deriving instance Elpi for LHL.IntCmpOp
