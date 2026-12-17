import LHLConc.Semantics

/-!
# Witness steps with an open result

`Reach.step` fixes a step's result to `.next r' σ'`. A step under `parLeft`/`parRight` computes its
result from the inner one (`StepRes.inPar`), so that equation cannot be solved before the inner
step is elaborated. For an `atomic` or `await` body, the inner step in turn needs the state, and
`parLeft`/`parRight` only pass the state down once they are unified with their goal. `reach_of_step`
leaves the result open (`?res`): the state flows down, the result flows up, and the rest of the
execution is a `ReachRes` goal that reduces to `Reach` (or to the fault) once the result is known.
Untrusted: proved against `LHLConc/Semantics.lean` and checked by the kernel.
-/

namespace LambdaHoare.Conc

open LHL LHL.Conc

/-- What remains to show after a step with result `res`. -/
def ReachRes (F : ProcTable) : StepRes → Except Fault State → Prop
  | .next r σ, o => Reach F r σ o
  | .fault k, o => o = .error k

-- @tg: implements:: [[decisions#Concurrency witnesses replayed as Reach derivations]]
theorem reach_of_step {F : ProcTable} {r : Rt} {σ : State} {res : StepRes} {o : Except Fault State}
    (h : CStep F r σ res) (rest : ReachRes F res o) : Reach F r σ o := by
  cases res with
  | next r' σ' => exact .step h rest
  | fault k => cases rest; exact .fault h

end LambdaHoare.Conc
