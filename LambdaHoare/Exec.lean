import LHL
import Elpi

/-!
# The execution layer

`lh_exec` is the ELPI program of λHoare's execution layer: the AST (`elpi/lh_ast.elpi`),
reflection (`elpi/lh_reflect.elpi`), evaluation (`elpi/lh_eval.elpi`), the big-step mirror
(`elpi/lh_bigstep.elpi`), printing (`elpi/lh_show.elpi`) and derivation reification
(`elpi/lh_reify.elpi`). Untrusted: it produces no theorem.
-/

open Elpi.Cmd

elpi_program lh_exec
elpi_accumulate lh_exec lp%{ accumulate lean. }%
elpi_accumulate lh_exec file "../elpi/lh_ast.elpi"
elpi_accumulate lh_exec file "../elpi/lh_reflect.elpi"
elpi_accumulate lh_exec file "../elpi/lh_eval.elpi"
elpi_accumulate lh_exec file "../elpi/lh_bigstep.elpi"
elpi_accumulate lh_exec file "../elpi/lh_show.elpi"
elpi_accumulate lh_exec file "../elpi/lh_reify.elpi"
