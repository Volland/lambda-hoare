import Common.Measure
import Differential.Gen
import Differential.Examples

/-!
M1 measurements (`lake env lean bench/M1.lean > bench/m1.log`, then
`python3 -I scripts/spike-result.py M1 bench/m1.log`): `#lh_run` on `arrayMax` at
`n = 4, 64, 1024`, reflection round trip per example program, the differential suites, and
`#lh_reify` on three runs. Not part of `lake test`.
-/

set_option Elab.async false
set_option maxHeartbeats 0

open LambdaHoare.Test LambdaHoare.Test.Gen

#measure "lh_run_arrayMax_n4" in #lh_run LHL.Examples.arrayMax (globals := [("n", 4)]) (fuel := 100)
#measure "lh_run_arrayMax_n64" in #lh_run LHL.Examples.arrayMax (globals := [("n", 64)]) (fuel := 1000)
#measure "lh_run_arrayMax_n1024" in #lh_run LHL.Examples.arrayMax (globals := [("n", 1024)]) (fuel := 10000)

#measure "reflect_arrayMax" in lh_reflect_roundtrip LHL.Examples.arrayMax "m1.arrayMax"
#measure "reflect_arrayMaxBuggy" in lh_reflect_roundtrip LHL.Examples.arrayMaxBuggy "m1.arrayMaxBuggy"
#measure "reflect_svSafe" in lh_reflect_roundtrip LHL.Examples.svSafe "m1.svSafe"
#measure "reflect_svBug" in lh_reflect_roundtrip LHL.Examples.svBug "m1.svBug"
#measure "reflect_factProg" in lh_reflect_roundtrip LHL.Examples.factProg "m1.factProg"
#measure "reflect_clampProg" in lh_reflect_roundtrip LHL.Examples.clampProg "m1.clampProg"
#measure "reflect_bytesProg" in lh_reflect_roundtrip LHL.Examples.bytesProg "m1.bytesProg"
#measure "reflect_counterProg" in lh_reflect_roundtrip LHL.Examples.counterProg "m1.counterProg"
#measure "reflect_searchProg" in lh_reflect_roundtrip LHL.Examples.searchProg "m1.searchProg"
#measure "reflect_divProg" in lh_reflect_roundtrip LHL.Examples.divProg "m1.divProg"
#measure "reflect_noValProg" in lh_reflect_roundtrip LHL.Examples.noValProg "m1.noValProg"
#measure "reflect_vacuousProg" in lh_reflect_roundtrip LHL.Examples.vacuousProg "m1.vacuousProg"

#measure "differential_examples_38_runs" in #lh_diff exampleCases
#measure "differential_random_200_programs" in #lh_diff genCases
#measure "differential_random_1000_expressions" in #lh_ediff genExprs

#measure "reify_svBug" in #lh_reify m1.svBug_run LHL.Examples.svBug (havoc := [99]) (fuel := 10)
#measure "reify_searchProg" in #lh_reify m1.search_run LHL.Examples.searchProg (globals := [("n", 3)]) (arrays := [("a", [5, 0, 7])]) (fuel := 20)
#measure "reify_factProg_k5" in #lh_reify m1.fact_run LHL.Examples.factProg (globals := [("k", 5)])
