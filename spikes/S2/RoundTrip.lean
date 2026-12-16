import LHL
import Elpi
import Common.Measure

/-!
S2: the hand-written reflection (`elpi/lh_reflect.elpi`) round-trips every example program.
`lh_roundtrip P "N"` reflects the Lean program `P` to the ELPI AST, reifies it back to a Lean
term and defines `N` with it; `#guard` then compares `N` with `P` by `LHL.Program`'s
`DecidableEq`. The Lean value wins: a disagreement is a bug in the clauses.
-/

open Elpi.Cmd

elpi_program s2
elpi_accumulate s2 lp%{ accumulate lean. }%
elpi_accumulate s2 file "../../elpi/lh_ast.elpi"
elpi_accumulate s2 file "../../elpi/lh_reflect.elpi"
elpi_accumulate s2 lp%{
  pred main i:list argument.
  main [trm P, str S] :-
    lh.reflect.prog P A, lh.reify.prog A T,
    lean.defeq T P,
    lean.string->name S N,
    lean.add_decl (lean.def N {{LHL.Program}} T).
}%
elpi_command lh_roundtrip := s2
elpi_export lh_roundtrip

set_option Elab.async false

#measure "arrayMax" in lh_roundtrip LHL.Examples.arrayMax "rt.arrayMax"
#measure "arrayMaxBuggy" in lh_roundtrip LHL.Examples.arrayMaxBuggy "rt.arrayMaxBuggy"
#measure "svSafe" in lh_roundtrip LHL.Examples.svSafe "rt.svSafe"
#measure "svBug" in lh_roundtrip LHL.Examples.svBug "rt.svBug"
#measure "factProg" in lh_roundtrip LHL.Examples.factProg "rt.factProg"
#measure "clampProg" in lh_roundtrip LHL.Examples.clampProg "rt.clampProg"
#measure "bytesProg" in lh_roundtrip LHL.Examples.bytesProg "rt.bytesProg"
#measure "counterProg" in lh_roundtrip LHL.Examples.counterProg "rt.counterProg"
#measure "searchProg" in lh_roundtrip LHL.Examples.searchProg "rt.searchProg"
#measure "divProg" in lh_roundtrip LHL.Examples.divProg "rt.divProg"
#measure "noValProg" in lh_roundtrip LHL.Examples.noValProg "rt.noValProg"
#measure "vacuousProg" in lh_roundtrip LHL.Examples.vacuousProg "rt.vacuousProg"

-- @tg: verifies:: [[openspec:lh-workspace#Reflection route for LHL types#Derived reflection round-trips arrayMaxBody]]
#guard rt.arrayMax == LHL.Examples.arrayMax
#guard rt.arrayMax.procs.head?.map (·.2.body) == some LHL.Examples.arrayMaxBody

-- @tg: verifies:: [[openspec:lh-workspace#Reflection route for LHL types#Lean value wins on round-trip disagreement]]
-- @tg: verifies:: [[openspec:lh-workspace#Program unfolding inside an ELPI tactic#Reflected tree agrees with the Lean program]]
#guard rt.arrayMaxBuggy == LHL.Examples.arrayMaxBuggy
#guard rt.svSafe == LHL.Examples.svSafe
#guard rt.svBug == LHL.Examples.svBug
#guard rt.factProg == LHL.Examples.factProg
#guard rt.clampProg == LHL.Examples.clampProg
#guard rt.bytesProg == LHL.Examples.bytesProg
#guard rt.counterProg == LHL.Examples.counterProg
#guard rt.searchProg == LHL.Examples.searchProg
#guard rt.divProg == LHL.Examples.divProg
#guard rt.noValProg == LHL.Examples.noValProg
#guard rt.vacuousProg == LHL.Examples.vacuousProg

-- Regression (found by S2): a bare `{{@List.nil}}` head left its universe level unassigned, so
-- every program with an empty list failed `lean.defeq`. The Lean value won; the clause changed.
/-- info: T = {{[]}} -/
#guard_msgs in
#elpi s2 lp%{ lh.reify.list {{LHL.Var}} (lh.reify.name "LHL.Var") [] T, lean.defeq T {{([] : List LHL.Var)}} }%
