import Differential.Gen

/-! The random suite: 200 generated programs against `LHL.Interp.run` and 1000 generated
expressions against `LHL.evalExpr` (`scripts/gen-random-programs.py`, fixed seed). -/

namespace LambdaHoare.Test.Gen

#lh_diff genCases

#lh_ediff genExprs

end LambdaHoare.Test.Gen
