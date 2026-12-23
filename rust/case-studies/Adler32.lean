import LambdaHoareRust.Proof.Plan
import LambdaHoareRust.Std.Ext
import adler32.Image.new
import adler32.Image.from_value
import adler32.Image.hash
import adler32.Image.do1
import adler32.Image.update
import adler32.Image.remove

/-!
`adler32` 1.2.0 (R4 case study): the checksum's state functions, proved against specs over the
numbers they compute. Each theorem is about the program under our semantics (conformance-tested
against rustc and Miri), not about rustc's output. The one assumed contract is in `ext`.
-/

namespace LambdaHoare.Rust.Out.adler32
open LambdaHoare.Rust LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

/-- The assumed `std` contracts: function 7 is `<u32 as From<u8>>::from`. -/
def ext : ExtContract := std_ext% (do1.opaques ++ update.opaques ++ remove.opaques)

/-- `RollingAdler32 { a: u32, b: u32 }`. -/
abbrev State : Ty := .adt [[.int .u32, .int .u32]]

@[reducible] def new.spec : Spec where
  pre args := ArgsTy args List.nil ∧ True
  post _ r _ := match r with
    | .v_adt _ (.v_cons (.v_int _ a) (.v_cons (.v_int _ b) _)) => a.toNat = 1 ∧ b.toNat = 0
    | _ => False
/-- `new()` is the hash of the empty input: `a = 1`, `b = 0`. -/
theorem new_holds : FnHolds (fun _ => none) new.table new.id new.spec := by lh_rs_wp

@[reducible] def from_value.spec : Spec where
  pre args := ArgsTy args [.val (.int .u32)] ∧ True
  post args r _ := match args, r with
    | [.val (.v_int _ x)], .v_adt _ (.v_cons (.v_int _ a) (.v_cons (.v_int _ b) _)) =>
        a.toNat = x.toNat % 65536 ∧ b.toNat = x.toNat / 65536
    | _, _ => False
/-- `from_value(x)` splits `x` into its low and high halves. -/
theorem from_value_holds :
    FnHolds (fun _ => none) from_value.table from_value.id from_value.spec := by lh_rs_wp

@[reducible] def hash.spec : Spec where
  pre args := ArgsTy args [.shr State] ∧
    (match args with
     | [.shr (.v_adt _ (.v_cons (.v_int _ a) (.v_cons (.v_int _ b) _)))] =>
         a.toNat < 65521 ∧ b.toNat < 65521
     | _ => False)
  post args r _ := match args, r with
    | [.shr (.v_adt _ (.v_cons (.v_int _ a) (.v_cons (.v_int _ b) _)))], .v_int _ h =>
        h.toNat = b.toNat * 65536 + a.toNat
    | _, _ => False
/-- `hash()` of a reduced state packs `b` and `a` into one `u32`. -/
theorem hash_holds : FnHolds (fun _ => none) hash.table hash.id hash.spec := by lh_rs_wp

@[reducible] def do1.spec : Spec where
  pre args := ArgsTy args [.mut (.int .u32), .mut (.int .u32), .shr (.slice (.int .u8))] ∧
    (match args with
     | [.mut (.v_int _ a), .mut (.v_int _ b), .shr (.v_array es)] =>
         0 < es.len ∧ a.toNat + 255 < 2 ^ 32 ∧ b.toNat + a.toNat + 255 < 2 ^ 32
     | _ => False)
  post args _ fs := match args, fs with
    | [.mut (.v_int _ a), .mut (.v_int _ b), .shr (.v_array es)],
      [some (.v_int _ a'), some (.v_int _ b')] =>
        match es.nth 0 with
        | some (.v_int _ x) => a'.toNat = a.toNat + x.toNat ∧ b'.toNat = b.toNat + a'.toNat
        | _ => False
    | _, _ => False
/-- `do1(a, b, buf)` adds `buf[0]` to `a`, then `a` to `b`, when neither sum overflows. -/
theorem do1_holds : FnHolds ext do1.table do1.id do1.spec := by lh_rs_wp

@[reducible] def update.spec : Spec where
  pre args := ArgsTy args [.mut State, .val (.int .u8)] ∧
    (match args with
     | [.mut (.v_adt _ (.v_cons (.v_int _ a) (.v_cons (.v_int _ b) _))), _] =>
         a.toNat < 65521 ∧ b.toNat < 65521
     | _ => False)
  post args _ fs := match args, fs with
    | [.mut (.v_adt _ (.v_cons (.v_int _ a) (.v_cons (.v_int _ b) _))), .val (.v_int _ x)],
      [some (.v_adt _ (.v_cons (.v_int _ a') (.v_cons (.v_int _ b') _)))] =>
        a'.toNat = (a.toNat + x.toNat) % 65521 ∧ b'.toNat = (b.toNat + a'.toNat) % 65521
    | _, _ => False
-- @tg: implements:: [[openspec:rs-std-contracts#Crate case studies]] {confidence: partial}
/-- `update(x)` is one step of Adler-32 (RFC 1950) and never overflows. -/
theorem update_holds : FnHolds ext update.table update.id update.spec := by lh_rs_wp

@[reducible] def remove.spec : Spec where
  pre args := ArgsTy args [.mut State, .val (.int .usize), .val (.int .u8)] ∧
    (match args with
     | [.mut (.v_adt _ (.v_cons (.v_int _ a) (.v_cons (.v_int _ b) _))), .val (.v_int _ n), _] =>
         a.toNat < 65521 ∧ b.toNat < 65521 ∧ n.toNat ≤ 65521
     | _ => False)
  post args _ fs := match args, fs with
    | [.mut (.v_adt _ (.v_cons (.v_int _ a) (.v_cons (.v_int _ b) _))), .val (.v_int _ n),
       .val (.v_int _ x)],
      [some (.v_adt _ (.v_cons (.v_int _ a') (.v_cons (.v_int _ b') _)))] =>
        a'.toNat = (a.toNat + 65521 - x.toNat) % 65521 ∧
        b'.toNat = (b.toNat + 65520 + (65521 - n.toNat) * x.toNat) % 65521
    | _, _ => False
/-- `remove(size, x)` takes back the byte fed `size` bytes ago, for `size ≤ 65521`. The bound is
needed: for a large enough `size` the product wraps modulo `2^32` and the hash is wrong
(`REPORT.md`). -/
theorem remove_holds : FnHolds ext remove.table remove.id remove.spec := by lh_rs_wp

end LambdaHoare.Rust.Out.adler32
