# Checking the size of the name set and the class of words

13 December 2026 · [issue 96](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/96) · [reviewed source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/28403c9dd74a7e6952bc3ea21f913a17011e7147/formal/FrontierResearch/Collisions.lean)

An independent reader inspected the three new modules against the original quantifiers. See the [gate audit](disjoin.md) for the first part. This was a static reading. The reader did not build or edit the code.

* The list contains exactly the pairs i < j ≤ n. The reader checked both directions of the fold and the substitution and renaming theorems. Distinct variables have unequal normal forms. The pigeonhole step applies to every map on the first n + 1 indices with values below n.
* `Prefixes` covers arbitrary weak reducts of each recursive generator. The reader confirmed the exclusions of terminal stacks for these generators, Ω and I. The integrator checked that the implemented proof is by closure under every weak step. It has no need to select a preferred weak strategy.
* The reader checked `Plain.passive`. The integrator checked that the conditions for 0 and for 1 hold for the **same** ready occurrence reached by the **same** path. The two singleton conditions then exclude all names. The path may be empty, and both branches of a split are covered by `Part`.
* The reader found no critical error in `no_fixed_range` or its dependencies. The integrator checked the unequal default, the vacuous implication for n = 0 and the first nonempty test at n = 1. See [A036](../research/approaches/A036.md).

The reader agreed that the words may depend on the proposed range. No fixed closed pair or program is shown to need infinitely many slots. The theorem does not prove that the exhibited open comparisons occur along paths from the closed input language. No dissent remains on these points.
