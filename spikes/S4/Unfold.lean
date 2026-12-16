import LHL
import Elpi
import Common.Measure
-- @tg: implements:: [[openspec:lh-workspace#Program unfolding inside an ELPI tactic]]

/-!
S4: an ELPI query unfolds a named LHL program to constructors (`lean.whnf`) and prints the
reflected tree in the AST of `elpi/lh_ast.elpi`. Literals in every Lean form become ELPI ints.
-/

open Elpi.Cmd

elpi_program s4
elpi_accumulate s4 lp%{ accumulate lean. }%
elpi_accumulate s4 file "../../elpi/lh_ast.elpi"
elpi_accumulate s4 file "../../elpi/lh_reflect.elpi"

-- @tg: verifies:: [[openspec:lh-workspace#Program unfolding inside an ELPI tactic#arrayMax unfolds to constructors]]
/--
info: P = prog.mk ["n"] [pr "a" (e.gvar "n")] [pr "main" (proc.mk [] ["m", "i"] (c.seq (c.lassign "m" (e.aread "a" (e.lit 0))) (c.seq (c.lassign "i" (e.lit 1)) (c.while (b.icmp ic.lt (e.lvar "i") (e.gvar "n")) (c.seq (c.ite (b.icmp ic.gt (e.aread "a" (e.lvar "i")) (e.lvar "m")) (c.lassign "m" (e.aread "a" (e.lvar "i"))) c.skip) (c.lassign "i" (e.ibin ib.add (e.lvar "i") (e.lit 1))))))))] "main"
-/
#guard_msgs in
#elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.arrayMax}} P }%

-- @tg: verifies:: [[openspec:lh-workspace#Program unfolding inside an ELPI tactic#Integer literals are normalised]]
/-- info: P = prog.mk ["n"] [pr "a" (e.gvar "n")] [pr "main" (proc.mk [] ["m", "i"] (c.seq (c.lassign "m" (e.lit 0)) (c.seq (c.lassign "i" (e.lit 0)) (c.while (b.icmp ic.lt (e.lvar "i") (e.gvar "n")) (c.seq (c.ite (b.icmp ic.gt (e.aread "a" (e.lvar "i")) (e.lvar "m")) (c.lassign "m" (e.aread "a" (e.lvar "i"))) c.skip) (c.lassign "i" (e.ibin ib.add (e.lvar "i") (e.lit 1))))))))] "main" -/
#guard_msgs in
#elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.arrayMaxBuggy}} P }%

/-- info: L = [e.gvar "g", e.lit 0, e.lit 255] -/
#guard_msgs in
#elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.clampProg}} (prog.mk _ _ [_, pr "main" (proc.mk _ _ (c.seq (c.lcall _ _ L) _))] _) }%

-- `(-1 : LHL.Expr)` is `Expr.intUnop .neg (.lit 1)` in Lean (the `Neg Expr` instance), and the
-- reflection keeps it; a negative *literal* is `Expr.lit (-1)`.
/-- info: X = [e.iun iu.neg (e.lit 1), e.lit -1, e.lit -7, e.lit 3, e.lit -300] -/
#guard_msgs in
#elpi s4 lp%{ std.map [{{(-1 : LHL.Expr)}}, {{LHL.Expr.lit (-1)}}, {{LHL.Expr.lit (Neg.neg 7)}}, {{LHL.Expr.lit (Int.ofNat 3)}},
    {{LHL.Expr.lit (Int.negSucc 299)}}] lh.reflect.expr X }%

set_option Elab.async false
#measure "arrayMax" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.arrayMax}} _ }%
#measure "arrayMaxBuggy" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.arrayMaxBuggy}} _ }%
#measure "svSafe" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.svSafe}} _ }%
#measure "svBug" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.svBug}} _ }%
#measure "factProg" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.factProg}} _ }%
#measure "clampProg" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.clampProg}} _ }%
#measure "bytesProg" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.bytesProg}} _ }%
#measure "counterProg" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.counterProg}} _ }%
#measure "searchProg" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.searchProg}} _ }%
#measure "divProg" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.divProg}} _ }%
#measure "noValProg" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.noValProg}} _ }%
#measure "vacuousProg" in #elpi s4 lp%{ lh.reflect.prog {{LHL.Examples.vacuousProg}} _ }%
