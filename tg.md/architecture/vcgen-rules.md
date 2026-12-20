---
type: Concept
openspec: [lh-vcgen]
---
# VCGen rules

LHL's verification-condition generator (`LHL/Vcgen/Vcgen.lean` at LHL 1cd8c69): the equations of `annotAux`, `vcj` and `rel`, each with its ELPI clause in `elpi/lh_vcgen.elpi`, and the markers the conditions keep.

## Annotation

`annotAux c is js` (`Vcgen/Vcgen.lean:142`) overlays the certificate's invariants on the loops in pre-order; λHoare certificates hold no cut, so every conditional gets `none`.

- defines:: [[openspec:lh-vcgen#VC clauses mirror vcj]]

| Equation | Source | Clause |
|---|---|---|
| `annotAux.skip` | `Vcgen/Vcgen.lean:143` | `lh_vcgen.elpi:77` |
| `annotAux.lassign` | `Vcgen/Vcgen.lean:144` | `lh_vcgen.elpi:79` |
| `annotAux.gassign` | `Vcgen/Vcgen.lean:145` | `lh_vcgen.elpi:81` |
| `annotAux.store` | `Vcgen/Vcgen.lean:146` | `lh_vcgen.elpi:83` |
| `annotAux.havocL` | `Vcgen/Vcgen.lean:147` | `lh_vcgen.elpi:85` |
| `annotAux.havocG` | `Vcgen/Vcgen.lean:148` | `lh_vcgen.elpi:87` |
| `annotAux.assert` | `Vcgen/Vcgen.lean:149` | `lh_vcgen.elpi:89` |
| `annotAux.assume` | `Vcgen/Vcgen.lean:150` | `lh_vcgen.elpi:91` |
| `annotAux.ret` | `Vcgen/Vcgen.lean:151` | `lh_vcgen.elpi:93` |
| `annotAux.retv` | `Vcgen/Vcgen.lean:152` | `lh_vcgen.elpi:95` |
| `annotAux.call` | `Vcgen/Vcgen.lean:153` | `lh_vcgen.elpi:97` |
| `annotAux.lcall` | `Vcgen/Vcgen.lean:154` | `lh_vcgen.elpi:99` |
| `annotAux.seq` | `Vcgen/Vcgen.lean:155` | `lh_vcgen.elpi:101` |
| `annotAux.ite` | `Vcgen/Vcgen.lean:159` | `lh_vcgen.elpi:104` |
| `annotAux.whileDo` | `Vcgen/Vcgen.lean:163` | `lh_vcgen.elpi:108` |

## Generator

`vcj F Γ U V σ₀ R k c K σ` (`Vcgen/Vcgen.lean:516`) is the generator in continuation style; one clause per equation, the conditional's two (`none`, `some` cut) separately.

- defines:: [[openspec:lh-vcgen#VC clauses mirror vcj]]

| Equation | Source | Clause |
|---|---|---|
| `vcj.skip` | `Vcgen/Vcgen.lean:518` | `lh_vcgen.elpi:273` |
| `vcj.lassign` | `Vcgen/Vcgen.lean:519` | `lh_vcgen.elpi:275` |
| `vcj.gassign` | `Vcgen/Vcgen.lean:521` | `lh_vcgen.elpi:279` |
| `vcj.store` | `Vcgen/Vcgen.lean:523` | `lh_vcgen.elpi:283` |
| `vcj.havocL` | `Vcgen/Vcgen.lean:527` | `lh_vcgen.elpi:292` |
| `vcj.havocG` | `Vcgen/Vcgen.lean:528` | `lh_vcgen.elpi:295` |
| `vcj.assert` | `Vcgen/Vcgen.lean:529` | `lh_vcgen.elpi:298` |
| `vcj.assume` | `Vcgen/Vcgen.lean:531` | `lh_vcgen.elpi:302` |
| `vcj.ret` | `Vcgen/Vcgen.lean:534` | `lh_vcgen.elpi:306` |
| `vcj.retv` | `Vcgen/Vcgen.lean:535` | `lh_vcgen.elpi:309` |
| `vcj.call` | `Vcgen/Vcgen.lean:536` | `lh_vcgen.elpi:313` |
| `vcj.lcall` | `Vcgen/Vcgen.lean:540` | `lh_vcgen.elpi:318` |
| `vcj.seq` | `Vcgen/Vcgen.lean:544` | `lh_vcgen.elpi:325` |
| `vcj.ite_none` | `Vcgen/Vcgen.lean:546` | `lh_vcgen.elpi:330` |
| `vcj.ite_some` | `Vcgen/Vcgen.lean:554` | `lh_vcgen.elpi:341` |
| `vcj.whileDo` | `Vcgen/Vcgen.lean:568` | `lh_vcgen.elpi:345` |

## Join relation

`rel F Γ U V σ₀ k c σ σ'` (`Vcgen/Vcgen.lean:455`) is the relation a conditional's join continues from; one clause per equation.

- defines:: [[openspec:lh-vcgen#VC clauses mirror vcj]]

| Equation | Source | Clause |
|---|---|---|
| `rel.skip` | `Vcgen/Vcgen.lean:457` | `lh_vcgen.elpi:177` |
| `rel.lassign` | `Vcgen/Vcgen.lean:458` | `lh_vcgen.elpi:179` |
| `rel.gassign` | `Vcgen/Vcgen.lean:459` | `lh_vcgen.elpi:183` |
| `rel.store` | `Vcgen/Vcgen.lean:460` | `lh_vcgen.elpi:187` |
| `rel.havocL` | `Vcgen/Vcgen.lean:463` | `lh_vcgen.elpi:193` |
| `rel.havocG` | `Vcgen/Vcgen.lean:464` | `lh_vcgen.elpi:196` |
| `rel.assert` | `Vcgen/Vcgen.lean:465` | `lh_vcgen.elpi:199` |
| `rel.assume` | `Vcgen/Vcgen.lean:466` | `lh_vcgen.elpi:201` |
| `rel.ret` | `Vcgen/Vcgen.lean:468` | `lh_vcgen.elpi:206` |
| `rel.retv` | `Vcgen/Vcgen.lean:469` | `lh_vcgen.elpi:208` |
| `rel.call` | `Vcgen/Vcgen.lean:470` | `lh_vcgen.elpi:210` |
| `rel.lcall` | `Vcgen/Vcgen.lean:473` | `lh_vcgen.elpi:217` |
| `rel.seq` | `Vcgen/Vcgen.lean:477` | `lh_vcgen.elpi:226` |
| `rel.ite` | `Vcgen/Vcgen.lean:479` | `lh_vcgen.elpi:230` |
| `rel.whileDo` | `Vcgen/Vcgen.lean:485` | `lh_vcgen.elpi:238` |

## Markers

The conditions keep LHL's markers (`Vcgen/Vcgen.lean:306–311`), all plain definitions, so the ELPI conditions and `vcj`'s agree by definitional equality and the residual goals are named as LHL's `vc_split` names them.

- defines:: [[openspec:lh-vcgen#VC goals carry LHL's marker names]]

| Marker | Meaning | In a goal's tag |
|---|---|---|
| `At kind k P` | the `k`-th command of its kind (`assign`, `store`, `assert`, `assume`, `ret`, `call`, `if`, `while`) | `while1` |
| `Lbl t P` | a labelled part (`entry`, `inductive`, `frame`, `then`, `else`, `bounds`, `callee`, `pre`, `post`) | `inductive` |
| `Rest P` | the rest of the body: the tag starts again | — |
| `Hyp kind k P` | a hypothesis, named `<kind><k>` in the skeleton (`inv1`, `wframe1`, `guard1`, `cond1`, `callpost1`, `assume1`) | — |
| `Join k b P` | a conditional's branch in a join | — |
| `InProc name P` | a procedure's body | the procedure, first |

An evaluation fact ELPI cannot reduce is a goal of its own, tagged `<…>.eval` (`LambdaHoare.Vcgen.okThen_of`); a `returning` callee's exit goes through `LambdaHoare.Vcgen.retThen_returning`.
