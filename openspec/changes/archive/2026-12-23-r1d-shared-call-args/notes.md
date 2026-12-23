# Notes

- **Review.** The owner chose "`&` arguments only", asked for the edit to be shown, and approved it on 2026-12-23 before any proof was repaired. The approved rules did not change afterwards.
- **Helpers.** `cargs` needed `argview`, `argvk`, `cargsh`, `cargst` and `opqv`: lean-elpi clauses branch on a result through a helper family.
- **Order of faults.** The views are computed before the event is looked up, so a `&` that cannot be read is `f_stuck` even with an empty trace. Image `is_empty_gone` keeps this.
- **Repair.** `Det.lean` and `ExecFn.lean` were regenerated. By hand: the statement of `Opq.answer`, its arity in `splitOpq`, and one tactic step. `rsSplit` now simplifies `Strip` before it uses a contract; without that, `Vec.len` saw an unknown list. `Totality.lean` needed no change, since it covers no calls.
- **`Vec.len`** has `len < 2^64` in `pre`. No real vector is longer, but the model could hold one, and the answer would then not be its length.
- **Test number.** `cli.rs` pins Charon's declaration id of `Vec::push` in the fixture. It moved from 5 to 9 because the fixture has new functions.
- **Timing.** The machine was under other load, so times vary between runs (`bench/results/R1d.json`).
- **Not done here:** functions that return a borrow, hence the main loop of `adler32`.
