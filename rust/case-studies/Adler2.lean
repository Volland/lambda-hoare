import LambdaHoareRust.Proof.Plan
import LambdaHoareRust.Std.Ext
import adler2.Image.new
import adler2.Image.default
import adler2.Image.from_checksum
import adler2.Image.checksum

/-!
`adler2` 2.0.1 (R4 case study): building a checksum state and reading it back. `write_slice` and
`adler32_slice` are refused by the translator (`REPORT.md`). Each theorem is about the program
under our semantics (conformance-tested against rustc and Miri), not about rustc's output.
-/

namespace LambdaHoare.Rust.Out.adler2
open LambdaHoare.Rust LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The assumed `std` contracts: function 9 is `<u32 as From<u16>>::from`. -/
def ext : ExtContract := std_ext% checksum.opaques

/-- `Adler32 { a: u16, b: u16 }`. -/
abbrev State : Ty := .adt [[.int .u16, .int .u16]]

@[reducible] def new.spec : Spec where
  pre args := ArgsTy args List.nil ∧ True
  post _ r _ := match r with
    | .v_adt _ (.v_cons (.v_int _ a) (.v_cons (.v_int _ b) _)) => a.toNat = 1 ∧ b.toNat = 0
    | _ => False
/-- `new()` is the checksum of the empty input: `a = 1`, `b = 0`. -/
theorem new_holds : FnHolds (fun _ => none) new.table new.id new.spec := by lh_rs_wp
/-- `default()` is the same state. -/
theorem default_holds : FnHolds (fun _ => none) default.table default.id new.spec := by lh_rs_wp

@[reducible] def from_checksum.spec : Spec where
  pre args := ArgsTy args [.val (.int .u32)] ∧ True
  post args r _ := match args, r with
    | [.val (.v_int _ x)], .v_adt _ (.v_cons (.v_int _ a) (.v_cons (.v_int _ b) _)) =>
        a.toNat = x.toNat % 65536 ∧ b.toNat = x.toNat / 65536
    | _, _ => False
/-- `from_checksum(x)` splits `x` into its low and high halves. -/
theorem from_checksum_holds :
    FnHolds (fun _ => none) from_checksum.table from_checksum.id from_checksum.spec := by lh_rs_wp

@[reducible] def checksum.spec : Spec where
  -- every `State` has this shape; written out, so that the proof sees the fields
  pre args := ArgsTy args [.shr State] ∧
    (match args with
     | [.shr (.v_adt _ (.v_cons (.v_int _ _) (.v_cons (.v_int _ _) _)))] => True
     | _ => False)
  post args r _ := match args, r with
    | [.shr (.v_adt _ (.v_cons (.v_int _ a) (.v_cons (.v_int _ b) _)))], .v_int _ h =>
        h.toNat = b.toNat * 65536 + a.toNat
    | _, _ => False
-- @tg: implements:: [[openspec:rs-std-contracts#Crate case studies]] {confidence: partial}
/-- `checksum()` packs `b` and `a` into one `u32`, for every state. -/
theorem checksum_holds : FnHolds ext checksum.table checksum.id checksum.spec := by lh_rs_wp

end LambdaHoare.Rust.Out.adler2
