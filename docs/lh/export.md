# Export failures

`lh_export` prints a λHoare proof as the text of an LHL task region, then re-elaborates the
template with that region in a fresh `lean` process before returning it. It fails in three ways.

## The proof reaches a forbidden constant

`lh_export: the proof reaches C, forbidden in the A arm (arms/A.json), introduced under R`.
The built proof uses a constant from the arm's `proof_forbidden_constants`, under rule `R`,
either directly or through one of λHoare's own lemmas. No region is printed. Prove the goal
without that constant (for example, a WP proof must not appeal to `BigStep`).

## A definition outside the arm's closure is not a definition

`lh_export: … is not a definition`. The region may only use the modules the template imports.
λHoare copies the definitions it needs from outside that closure (certificate invariants,
helper predicates) into the region as `def lhx_<k>`. A theorem or an opaque constant cannot be
copied that way: state it in the certificate file as a definition, or prove it in the `using`
tactic.

## The region does not elaborate under the template's header

`lh_export: the region does not elaborate … line L of the region: … rule: R`. The printed
script failed where λHoare's own run succeeded. The message gives the region line, the rule
of the nearest `refine` step and Lean's error. This is a λHoare defect, not a property of the
program: report it with the region (it is in the `out` file only on success, so rerun with
`set_option lh.export.quiet false` to see it in the message).
