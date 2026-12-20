---
type: Concept
openspec: [lh-wp, lh-proof-layer]
---
# WP rules

LHL's weakest-precondition judgment `WpD F Γ c Q σ` (`LHL/WP/WP.lean`, 17 constructors at LHL 1cd8c69) and the `WPHelpers` lemmas the WP clauses emit, each with its ELPI clause.

## Constructors

One ELPI clause block per constructor of `WpD`, headed `% WpD.<ctor> — WP/WP.lean:L<n>`; `scripts/check-mirror.py --proof` holds the headers to these lines.

- defines:: [[openspec:lh-proof-layer#Proof rule clauses mirror WpD and HoareP]]

| Constructor | Source | Clause |
|---|---|---|
| `WpD.skip` | `WP/WP.lean:84` | `lh_wp.elpi:89` |
| `WpD.lassign` | `WP/WP.lean:87` | `lh_wp.elpi:92` |
| `WpD.gassign` | `WP/WP.lean:91` | `lh_wp.elpi:98` |
| `WpD.store` | `WP/WP.lean:95` | `lh_wp.elpi:104` |
| `WpD.havocL` | `WP/WP.lean:101` | `lh_wp.elpi:114` |
| `WpD.havocG` | `WP/WP.lean:104` | `lh_wp.elpi:118` |
| `WpD.assert` | `WP/WP.lean:107` | `lh_wp.elpi:122` |
| `WpD.assume_true` | `WP/WP.lean:111` | `lh_wp.elpi:132` |
| `WpD.assume_false` | `WP/WP.lean:116` | `lh_wp.elpi:135` |
| `WpD.ret` | `WP/WP.lean:119` | `lh_wp.elpi:146` |
| `WpD.retv` | `WP/WP.lean:122` | `lh_wp.elpi:150` |
| `WpD.seq` | `WP/WP.lean:127` | `lh_wp.elpi:41` |
| `WpD.ite_true` | `WP/WP.lean:131` | `lh_wp.elpi:51` |
| `WpD.ite_false` | `WP/WP.lean:135` | `lh_wp.elpi:54` |
| `WpD.whileDo` | `WP/WP.lean:142` | `lh_wp.elpi:74` |
| `WpD.call` | `WP/WP.lean:151` | `lh_wp.elpi:157` |
| `WpD.lcall` | `WP/WP.lean:159` | `lh_wp.elpi:169` |

## Helpers emitted

Lemmas of `LHL.WP.WPHelpers` (the wp arm's scope) that the clauses emit instead of a constructor, where LHL proves the combined rule.

- defines:: [[openspec:lh-wp#WP guards split in Lean]]

| Lemma | Source | Used for |
|---|---|---|
| `LHL.WP.WpD.ite_cases` | `WP/WPHelpers.lean:462` | a guard ELPI cannot decide |
| `LHL.WP.WpD.assume` | `WP/WPHelpers.lean:522` | `assume` with a decided guard |
| `LHL.WP.WpD.assume_iff` | `WP/WPHelpers.lean:605` | `assume` with an undecided guard |
| `LHL.WP.WpD.lcall_returning` | `WP/WPHelpers.lean:1204` | `x := CALL p …` by a returning contract |
| `LHL.WP.WpD.call_returning` | `WP/WPHelpers.lean:1217` | `CALL p …` by a returning contract |
| `LHL.WP.WpD.call_void` | `WP/WPHelpers.lean:1230` | `CALL p …` by a void contract |
| `LHL.WP.programProvable_of_specs` | `WP/WPHelpers.lean:1167` | the program driver: one body goal per procedure |
