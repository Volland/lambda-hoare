# The lh arm (λHoare certificates)

The lh arm asks the model for a certificate, not a proof. λHoare's `lh_hoare` builds the Hoare
derivation by higher-order unification and closes the side conditions; the result is exported
into the hoare arm's task file and graded there by LHL's grader.

## What the model is told

> You prove `<name>_ok` by writing a certificate in `Cert.lean`, not a proof. A certificate is
> an `LHL.Vcgen.Annots` value named `cert`: for each procedure, its contract (`spec`, ignored
> for `main`, whose contract is the task's), one loop invariant per `WHILE` in program order
> (`invs`, each `fun σ₀ σ => …` over the entry state `σ₀` and the current state `σ`), and
> `arity`. Write no intermediate assertion: `cuts` must stay empty, since λHoare finds every
> assertion between loops by unification. You may add definitions and lemmas above `cert` and a
> `using` tactic for the side conditions λHoare's automation leaves open (`def lh_using : …` is
> not needed: write `-- using: <tactic>` on the last line of `Cert.lean`).
>
> `./check` runs `lh_hoare` on your certificate, exports the proof into the hoare arm's
> `Task.lean` and grades it with LHL's grader. A failing check names the Hoare rule and premise
> that failed, the goal, the certificate entry it came from and a documentation page under
> `docs/lh/`. A failing check says only that the certificate was not accepted, never that the
> program is incorrect.

## Proof patterns

- An invariant states the loop counter's bounds, what the loop has computed so far (`take`,
  `sum`, `foldl` over the prefix seen), and a frame: `σ.glob = σ₀.glob`, or for arrays the loop
  writes, `σ.glob.vars = σ₀.glob.vars` and the untouched arrays.
- When the exit condition of a loop gives `¬ (i < n)` and the invariant `i ≤ n`, the post
  follows with `i = n`: keep both bounds in the invariant.
- A nested loop's invariant repeats the outer invariant's facts it needs.
