import LHL
import Elpi

/-!
# Reflection of LHL programs

`elpi/lh_reflect.elpi` reads a Lean term of type `LHL.Program` (and its parts) into the ELPI AST
of `elpi/lh_ast.elpi`, one clause per constructor, unfolding with `lean.whnf`; `lh.reify.*`
writes it back. An unreadable subterm is an error naming it and its type, never a skip.

`lh_reflect_roundtrip P "N"` reflects `P`, reifies it back, checks the result is definitionally
equal to `P` and defines `N` with it, so `#guard N == P` can compare them by `DecidableEq`.
-/

open Elpi.Cmd

-- @tg: implements:: [[openspec:lh-exec#Reflection of Lean programs]]
elpi_program lh_reflect
elpi_accumulate lh_reflect lp%{ accumulate lean. }%
elpi_accumulate lh_reflect file "../elpi/lh_ast.elpi"
elpi_accumulate lh_reflect file "../elpi/lh_reflect.elpi"
elpi_accumulate lh_reflect lp%{
  pred main i:list argument.
  main [trm P, str S] :-
    lh.reflect.prog P A, lh.reify.prog A T,
    lean.defeq T P,
    lean.string->name S N,
    lean.add_decl (lean.def N {{LHL.Program}} T).
}%
elpi_command lh_reflect_roundtrip := lh_reflect
elpi_export lh_reflect_roundtrip

-- `lh_reflect_cmd (c)`: a tactic that reflects the command `c` (elaborated in the goal's
-- context) and closes `True`; used to test reflection errors on local variables.
elpi_program lh_reflect_probe
elpi_accumulate lh_reflect_probe lp%{ accumulate lean. }%
elpi_accumulate lh_reflect_probe file "../elpi/lh_ast.elpi"
elpi_accumulate lh_reflect_probe file "../elpi/lh_reflect.elpi"
elpi_accumulate lh_reflect_probe lp%{
  accumulate lean.ltac.
  pred solve i:goal, i:list argument, o:list goal.
  solve G [trm C] Gs :- lh.reflect.cmd C _, lean.ltac.exact {{True.intro}} G Gs.
}%
elpi_tactic lh_reflect_cmd := lh_reflect_probe
