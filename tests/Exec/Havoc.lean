import LambdaHoare

/-! Enumeration mode of `lh.havoc.choose`: candidates from hypothetical clauses, choices
recorded, each recording replayed in oracle mode. -/

open Elpi.Cmd

-- @tg: verifies:: [[openspec:lh-exec#Havoc choices#Enumerated choices replay as an oracle]]
/--
info: Prog = prog.mk [] [] [pr "main" (proc.mk [] ["x", "y"] (c.seq (c.havocl "x") (c.seq (c.assume (b.and (b.icmp ic.le (e.lit 0) (e.lvar "x")) (b.icmp ic.lt (e.lvar "x") (e.lit 100)))) (c.seq (c.lassign "y" (e.ibin ib.mul (e.lvar "x") (e.lit 2))) (c.assert (b.icmp ic.lt (e.lvar "y") (e.lit 100)))))))] "main", S = st [] [] [], O_ = X0, R_ = X0, O2_ = X0, L = [lh.enum.replay (prog.mk [] [] [pr "main" (proc.mk [] ["x", "y"] (c.seq (c.havocl "x") (c.seq (c.assume (b.and (b.icmp ic.le (e.lit 0) (e.lvar "x")) (b.icmp ic.lt (e.lvar "x") (e.lit 100)))) (c.seq (c.lassign "y" (e.ibin ib.mul (e.lvar "x") (e.lit 2))) (c.assert (b.icmp ic.lt (e.lvar "y") (e.lit 100)))))))] "main") 10 (st [] [] []) [0, 99] (o.done (r.ok (x.ok (st [] [] [pr "x" 0, pr "y" 0]))) (enum [0])) [0] (o.done (r.ok (x.ok (st [] [] [pr "x" 0, pr "y" 0]))) (orc [])), 
 lh.enum.replay (prog.mk [] [] [pr "main" (proc.mk [] ["x", "y"] (c.seq (c.havocl "x") (c.seq (c.assume (b.and (b.icmp ic.le (e.lit 0) (e.lvar "x")) (b.icmp ic.lt (e.lvar "x") (e.lit 100)))) (c.seq (c.lassign "y" (e.ibin ib.mul (e.lvar "x") (e.lit 2))) (c.assert (b.icmp ic.lt (e.lvar "y") (e.lit 100)))))))] "main") 10 (st [] [] []) [0, 99] (o.done (r.err f.assertionFailed) (enum [99])) [99] (o.done (r.err f.assertionFailed) (orc []))]
-/
#guard_msgs in
#elpi lh_exec lp%{
  lh.reflect.prog {{LHL.Examples.svBug}} Prog, lh.entry Prog [] [] S,
  std.findall (lh.enum.replay Prog 10 S [0, 99] O_ R_ O2_) L }%
