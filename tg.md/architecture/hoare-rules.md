---
type: Concept
openspec: [lh-hoare, lh-proof-layer]
---
# Hoare rules

LHL's Hoare judgment `HoareP F Γ P c Q` (`LHL/Hoare/Hoare.lean`, 15 constructors at LHL 1cd8c69) and the backward rules of `HoareHelpers` the Hoare clauses emit, each with its ELPI clause.

## Constructors

One ELPI clause block per constructor of `HoareP`, headed `% HoareP.<ctor> — Hoare/Hoare.lean:L<n>`; `scripts/check-mirror.py --proof` holds the headers to these lines.

- defines:: [[openspec:lh-proof-layer#Proof rule clauses mirror WpD and HoareP]]

| Constructor | Source | Clause |
|---|---|---|
| `HoareP.skip` | `Hoare/Hoare.lean:81` | `lh_hoare.elpi:68` |
| `HoareP.lassign` | `Hoare/Hoare.lean:84` | `lh_hoare.elpi:70` |
| `HoareP.gassign` | `Hoare/Hoare.lean:87` | `lh_hoare.elpi:72` |
| `HoareP.store` | `Hoare/Hoare.lean:90` | `lh_hoare.elpi:74` |
| `HoareP.havocL` | `Hoare/Hoare.lean:95` | `lh_hoare.elpi:76` |
| `HoareP.havocG` | `Hoare/Hoare.lean:98` | `lh_hoare.elpi:78` |
| `HoareP.assert` | `Hoare/Hoare.lean:101` | `lh_hoare.elpi:80` |
| `HoareP.assume` | `Hoare/Hoare.lean:104` | `lh_hoare.elpi:82` |
| `HoareP.ret` | `Hoare/Hoare.lean:107` | `lh_hoare.elpi:84` |
| `HoareP.retv` | `Hoare/Hoare.lean:110` | `lh_hoare.elpi:86` |
| `HoareP.call` | `Hoare/Hoare.lean:113` | `lh_hoare.elpi:88` |
| `HoareP.lcall` | `Hoare/Hoare.lean:118` | `lh_hoare.elpi:92` |
| `HoareP.seq` | `Hoare/Hoare.lean:124` | `lh_hoare.elpi:39` |
| `HoareP.ite` | `Hoare/Hoare.lean:128` | `lh_hoare.elpi:50` |
| `HoareP.whileDo` | `Hoare/Hoare.lean:133` | `lh_hoare.elpi:55` |

## Backward rules emitted

Each command is derived by a backward rule of `LHL.Hoare.HoareHelpers` (the hoare arm's scope) whose precondition Lean infers; `strengthen` joins it to the body's entry, and `seq_bw` takes the inferred assertion between commands.

- defines:: [[openspec:lh-hoare#Hoare intermediate assertions by unification]]

| Lemma | Source |
|---|---|
| `LHL.Hoare.strengthen` | `Hoare/HoareHelpers.lean:524` |
| `LHL.Hoare.skip_bw` | `Hoare/HoareHelpers.lean:1564` |
| `LHL.Hoare.lassign_bw` | `Hoare/HoareHelpers.lean:1567` |
| `LHL.Hoare.gassign_bw` | `Hoare/HoareHelpers.lean:1572` |
| `LHL.Hoare.store_bw` | `Hoare/HoareHelpers.lean:1577` |
| `LHL.Hoare.havocL_bw` | `Hoare/HoareHelpers.lean:1583` |
| `LHL.Hoare.havocG_bw` | `Hoare/HoareHelpers.lean:1587` |
| `LHL.Hoare.assert_bw` | `Hoare/HoareHelpers.lean:1591` |
| `LHL.Hoare.assume_bw` | `Hoare/HoareHelpers.lean:1595` |
| `LHL.Hoare.ret_bw` | `Hoare/HoareHelpers.lean:1600` |
| `LHL.Hoare.retv_bw` | `Hoare/HoareHelpers.lean:1603` |
| `LHL.Hoare.call_returning_bw` | `Hoare/HoareHelpers.lean:1622` |
| `LHL.Hoare.lcall_returning_bw` | `Hoare/HoareHelpers.lean:1632` |
| `LHL.Hoare.call_void_bw` | `Hoare/HoareHelpers.lean:1643` |
| `LHL.Hoare.seq_bw` | `Hoare/HoareHelpers.lean:1691` |
| `LHL.Hoare.ite_bw` | `Hoare/HoareHelpers.lean:1697` |
| `LHL.Hoare.while_bw` | `Hoare/HoareHelpers.lean:1710` |
| `LHL.Hoare.programProvable_of_specs` | `Hoare/HoareHelpers.lean:1768` |
