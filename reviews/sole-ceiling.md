# Review of the hidden occurrence and the proof ceiling

14 December 2026 · [issue 421](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/421) · [argument](../notes/2026-12-14-sole-ceiling.md) · [clarifications](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/f428f68fae5d6f8ff9efe0b76260ab0ad79211b7)

The independent reader first tested the idea against the earlier paper. The earlier address only enters a whole tail. It does not reach a hidden occurrence automatically. The reader also questioned an active endpoint, bounds on newly generated symbols, arbitrary prefix counts and possible duplicates of a parameter.

**Reconstruction.** On reading the detailed path the reader found no counterexample under those assumptions. S_k bounds both terms. The endpoint need not be inert. It belongs to S_{k+D} and the induction at k+D excludes every S_k counterpart. The ceiling is chosen for each finite proof. A single common ceiling for the full congruence is never used. The reader accepted the argument from the last return and the path through a right operand by one right and du left choices.

**Conditions on the result.** The reader requested three clarifications.

1. Bound all rises. A right application to y on a chain beginning at a rigid nonleaf uses at most h added prefixes. A larger new Z must come from (yᵃx) y and is bounded by k+D. This also separates the concrete numerical bound from the conditional version. A Q rule can create a positive Z, but only through h.
2. Justify reaching the only literal constant. Strip prefixes and follow the operator of J or the parameter of a unary symbol. The syntax decreases strictly until a literal constant is reached. At i>1 the selected tail's only Y record makes that constant F_{i+D}. The tail (x y) U can introduce the other record (1,0) and is outside this argument when selected.
3. The reader suggested bounding stored prefixes to prevent a fresh high Z. The integrator checked that this extra restriction is unnecessary. These are projections of already computed values. A prefix is removed, never applied to a new operand. Formal rule openings substitute an opaque rigid argument. Thus large stored prefixes alone add no names. Full-system exclusions still apply to the smaller congruence, which need not have its own distance calculation.

The [article](../output/pdf/length.pdf#page=14) now explicitly treats left descent, arbitrary stored values and use of the full-system inequalities. The [source reading](proof-descent.md) tests the distinction between a literal occurrence and a return up to equality. This review concerns a restricted decision.
