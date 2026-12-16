import LambdaHoare

/-! Golden tests of `lh.eval`/`lh.beval` against the values `LHL.evalExpr` gives. -/

open Elpi.Cmd

/-- The empty state (all scalars `0`, all arrays empty) and `LHL.evalExpr` on it. -/
def σ₀ : LHL.State := { glob := { vars := fun _ => 0, arrs := fun _ => [] }, loc := fun _ => 0 }
def ref (e : LHL.Expr) : Option Int := match LHL.evalExpr e σ₀ with | .ok v => some v | .error _ => none

-- @tg: verifies:: [[openspec:lh-exec#Core syntax in ELPI#Absent names read their defaults]]
/-- info: R1 = r.ok 0, R2 = r.ok 0, R3 = r.err f.readOutOfBounds -/
#guard_msgs in
#elpi lh_exec lp%{ lh.eval (e.lvar "y") (st [] [] []) R1, lh.eval (e.gvar "g") (st [] [] []) R2,
  lh.eval (e.aread "a" (e.lit 0)) (st [] [] []) R3 }%

-- @tg: verifies:: [[openspec:lh-exec#Expression evaluation mirrors evalExpr#Euclidean division of negative numbers]]
/-- info: M = -7, R1 = r.ok -4, R2 = r.ok 1 -/
#guard_msgs in
#elpi lh_exec lp%{ M is 0 - 7, lh.eval (e.ibin ib.div (e.lit M) (e.lit 2)) (st [] [] []) R1,
  lh.eval (e.ibin ib.mod (e.lit M) (e.lit 2)) (st [] [] []) R2 }%

-- the values LHL gives, for the record
#guard ref (-7 / 2 : LHL.Expr) == some (-4)
#guard ref (-7 % 2 : LHL.Expr) == some 1

-- @tg: verifies:: [[openspec:lh-exec#Expression evaluation mirrors evalExpr#Short circuit hides a fault]]
/--
info: B = b.and (b.icmp ic.lt (e.lvar "i") (e.gvar "n")) (b.icmp ic.ne (e.aread "a" (e.lvar "i")) (e.lvar "x")), R = r.ok ff
-/
#guard_msgs in
#elpi lh_exec lp%{ lh.reflect.proc {{LHL.Examples.searchFind}} (proc.mk _ _ (c.seq _ (c.seq (c.while B _) _))),
  lh.beval B (st [pr "n" 0] [pr "a" []] [pr "i" 0, pr "x" 0]) R }%

-- @tg: verifies:: [[openspec:lh-exec#Expression evaluation mirrors evalExpr#BitVec wrap-around and signed reading]]
/-- info: S = st [] [] [], M = -128, N = -1, R1 = r.ok 0, R2 = r.ok -56, R3 = r.ok 128, R4 = r.ok 255 -/
#guard_msgs in
#elpi lh_exec lp%{ S = st [] [] [], M is 0 - 128, N is 0 - 1,
  lh.eval (e.bvbin 8 bb.add (e.lit 255) (e.lit 1)) S R1, lh.eval (e.bvscast 8 (e.lit 200)) S R2,
  lh.eval (e.bvbin 8 bb.sdiv (e.lit M) (e.lit N)) S R3, lh.eval (e.bvbin 8 bb.ashr (e.lit 128) (e.lit 9)) S R4 }%

#guard ref (.bvBinop 8 .add (.lit 255) (.lit 1)) == some 0
#guard ref (.bvSCast 8 (.lit 200)) == some (-56)
#guard ref (.bvBinop 8 .sdiv (.lit (-128)) (.lit (-1))) == some 128
#guard ref (.bvBinop 8 .ashr (.lit 128) (.lit 9)) == some 255

-- @tg: verifies:: [[openspec:lh-exec#Expression evaluation mirrors evalExpr#Faults by kind]]
/--
info: N = -1, S = st [pr "d" 0] [pr "a" [1]] [], R1 = r.err f.divisionByZero, R2 = r.err f.moduloByZero, R3 = r.err f.readOutOfBounds
-/
#guard_msgs in
#elpi lh_exec lp%{ N is 0 - 1, S = st [pr "d" 0] [pr "a" [1]] [],
  lh.eval (e.ibin ib.div (e.lit 100) (e.gvar "d")) S R1,
  lh.eval (e.bvbin 32 bb.urem (e.lit 5) (e.lit 0)) S R2, lh.eval (e.aread "a" (e.lit N)) S R3 }%
