# Rely-guarantee proofs: `lh_rg`

`lh_rg (cert := c)` proves `LHL.Conc.RG.ProgramProvable spec prog` from a certificate
`c : LambdaHoare.Conc.RGCert`. ELPI (`elpi/lh_conc_rg.elpi`, one clause per `Triple.*` rule of
LHLConc's `RG/Rules.lean`, `RG/Par.lean` and `RG/Call.lean`) writes a tactic script that applies the
rules backwards over `prog.main`, node by node. Lean runs the script and the kernel checks the
term. ELPI and the script are untrusted. `Triple`, `SafeN`, `StepSafe`, `CStep` and `BigStep` are
never unfolded, so the term stays inside the conc-rg arm.

A proof is a theorem about the program under LHL's semantics. A failure says that the
certificate (or the closer) was not enough. It never says that the program is incorrect.

## Certificates

`RGCert` holds what `ProgramProvable` quantifies over and the annotations `lh_rg` cannot infer.
Every annotation is a function of the entry state `σ₀`.

| Field | What | Used by |
|---|---|---|
| `Gh`, `table`, `rely`, `guar` | ghost type, contract table, `main`'s rely and guarantee | `ProgramProvable` |
| `pre`, `init` | `main`'s precondition and the entry ghost | `ProgramProvable`, its entry goal |
| `threads` | two `ThreadSpec`s (rely, guarantee, pre, post) per `par` node, in pre-order | `Triple.par` |
| `invs` | one invariant per `whileDo` node, in pre-order | `Triple.seq` before a loop |
| `branches` | `(node, P₁, P₂)`: the branch preconditions of an `ite`, or the body precondition and exit of a `whileDo` | `Triple.ite`, `Triple.whileDo` |
| `cuts` | `(node, M)`: the middle assertion of a `seq` | `Triple.seq` |
| `ghosts` | `(node, fun g σ => g')`: the ghost move of a basic command, `atomic` or `await` | the guarantee goals |
| `hints` | lemma and definition names: closer lemmas, definitions to unfold | the closer |
| `uses` | `(node, lemma)`: a lemma proving the node's whole triple, applied in place of the rule | any node |

Nodes are numbered in pre-order over `CCmd`, the root 0. `#lh_rg_nodes prog` prints them.
A node inside a `uses` subtree takes no annotation, and its `par` and `whileDo` nodes are not
counted. A `seq` without a cut gets its middle assertion from, in order:

1. the invariant of a loop that starts the second part;
2. a `uses` lemma for the first part, whose postcondition fixes it;
3. the weakest precondition of the second part when that part starts with an assignment or
   `skip`. The second part is proved first, and its rule fixes `M` by unification.

If none of these applies, the `seq` needs a cut.

An inferred weakest precondition need not be stable. In LHL's `Locked` example, before
`m := 0` it allows `holder = none`, and the other thread may then take the lock. The two
lock-holding cuts per thread that LHL's own `thread_rg` writes are needed there too.

A compound atomic body (more than one basic command) gets `AtomicPost` through
`AtomicPost.of_wp` from a `WpD` derivation built by `lh_rg_wpd` (loop-free bodies). Each exit's
ghost move and postcondition go to the closer.

The closer (`lh_rg_close_core`, `LambdaHoare/Region/ConcRG.lean`) tries the certificate's hint
theorems (`exact h`, applied to up to two hypotheses), action order (`Act.*`), the identity
guarantee, `Stable.*`, then `rg_simp` and `simp` with the hint definitions unfolded, then `omega`.

### Certificates from Meta's reference proofs

`certs/conc/parallelQuickSort.lean` and `certs/conc/gcCoarse/Lib.lean` copy their lemma
libraries from Meta's reference proofs (`refs/blogpost/conc-rg/`, Apache-2.0), as decision M5
allows. `bench/results/M6b.json` reports the certificate against the reference:

| Bench | Certificate lines | Reference lines | Script lines `lh_rg` writes |
|---|---|---|---|
| parallelQuickSort | 873 | 859 | 29 |
| gcCoarse | 2057 | 2043 | 35 |

For these two benches the certificates are as long as the references, and `lh_rg` writes only
the top of the proof. For quicksort that is `main`'s `ite` and `seq`. For gcCoarse it is the
`par`, the collector's loop and its two `seq`s. The procedure bodies, the threads and the phases
come from the reference's lemmas through `uses`.

## Reading a failure

Every failure names a rule, the node's pre-order index, the goal left and the certificate
field to fill:

```
lh_rg: Triple.seq at node 18 left a goal the closer does not prove
  goal:  Stable Gm (Region.wpL Gc (fun g x => g) { name := "i" } (V { name := "i" } + 1) ShInv)
  certificate field: cuts (or a hint lemma in `hints`)
```

| Rule | Field | What to give |
|---|---|---|
| `Triple.par` | `threads` | two thread specs per `par` node, or a `uses` lemma for the node |
| `Triple.whileDo` | `invs`, `branches` | one invariant per loop; `(node, body pre, exit)` |
| `Triple.seq` | `cuts` | a stable middle assertion for that node, or a hint proving the stability goal |
| `Triple.ite` | `branches` | `(node, P₁, P₂)` |
| basic commands, `atomic`, `await` | `ghosts`, `hints` | the ghost move; lemmas for the guarantee and postcondition |
| `uses` | `uses`, `hints` | the lemma's premises: hint lemmas |

A count mismatch fails before any rule runs. For example, `Triple.par` needs two thread specs
per `par` node.

## Export

`lh_rg_export template:="…/tasks/blogpost/conc-rg/<bench>.lean" lib:="<library file>"
(out:="…")? (cert := c)` proves the goal with `lh_rg`, then writes the task region:

1. the region code of `LambdaHoare/Region/ConcRG.lean`;
2. the certificate's library, between its `@region` markers;
3. the template's `_ok` statement and the script, with annotations written out as terms.

The export refuses a proof that reaches a constant forbidden in `arms/conc-rg.json`. It
elaborates the spliced template in a fresh `lean` process and checks `#print axioms`.
`python3 -I bench/run_lhl_tasks.py conc` exports and grades both benches with LHL's grader, the
only judge, and writes `bench/results/M6b.json`.

The library imports only the template's header. gcCoarse's reference lemmas do not elaborate
beside λHoare's own instances, so `certs/conc/gcCoarse/Lib.lean` is a module of its own.
