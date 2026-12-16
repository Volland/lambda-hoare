import RefuteCheck
import LHL.Bench.Textbook.ArrayMaxA

/-! The search domain (M2): `-3..3`, the program's and the spec's constants with their
neighbours, and BitVec boundaries per width. The first line `lh.search.go` yields is its header. -/

namespace LambdaHoare.Test.RefuteDomain

open Elpi.Cmd LHL

-- @tg: verifies:: [[openspec:lh-refute#Search domain with harvested constants#svBug's domain holds the program's constants]]
/--
info: Out = "{"t":"hdr","dom":[0,1,-1,2,-2,3,-3,99,100,101],"pc":[0,100,2],"sc":[],"ws":[],"pre":"elpi","havocs":1,"max":101,"sched":[100,1000,10000],"ints":[],"arrays":[],"big":[]}"
-/
#guard_msgs in
#elpi lh_refute lp%{ lh.search.go {{LHL.Examples.svBug}}
  {{fun (σ : LHL.State) => LHL.Spec.pre LHL.Examples.safetySpec σ}} "LHL.Examples"
  {{LHL.Examples.safetySpec}} 10000 Out, ! }%

/-- Additions at width 8 and a cast to width 32. -/
def bvProg : Program where
  ints := ["x"]
  arrays := []
  procs := [("main", proc [] ["y", "z"]
    ("y" ::= .bvBinop 8 .add (G "x") (.bvLit 8 1) ;;
     "z" ::= .bvCast 32 (V "y")))]
  main := "main"

-- @tg: verifies:: [[openspec:lh-refute#Search domain with harvested constants#BitVec boundaries are added per width]]
/--
info: Out = "{"t":"hdr","dom":[0,1,-1,2,-2,3,-3,127,-128,255,2147483647,-2147483648,4294967295],"pc":[1],"sc":[],"ws":[8,32],"pre":"elpi","havocs":0,"max":4294967295,"sched":[100,1000,10000],"ints":["x"],"arrays":[],"big":[]}"
-/
#guard_msgs in
#elpi lh_refute lp%{ lh.search.go {{LambdaHoare.Test.RefuteDomain.bvProg}}
  {{fun (σ : LHL.State) => LHL.Spec.pre LHL.Examples.safetySpec σ}} "LHL.Examples"
  {{LHL.Examples.safetySpec}} 10000 Out, ! }%

-- @tg: verifies:: [[openspec:lh-refute#Search domain with harvested constants#Spec constants are harvested]]
#lh_expect_ok ["harvested from the spec: [0, 1]"] :
    ¬ Holds Bench.Textbook.ArrayMaxA.spec Bench.Textbook.ArrayMaxA.program by
  lh_refute (trace := true)

end LambdaHoare.Test.RefuteDomain
