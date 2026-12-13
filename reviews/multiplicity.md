# Review of the two-letter obstruction

13 December 2026 · [issue 219](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/219) · internal, read-only Codex review recorded by the integrator

The source reviewer checked [ff80ba5](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/ff80ba5ad434baa55e82a36b311b8f410bcb4fae) and its extension [f40d674](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/f40d674b6bb08d5335ce7674b3cad16479408ca2). A [separate reader](all-paper.md) used the mathematical paper alone.

**Accepted scope.** For a pure variable target and a count at most k, a positive finite head proof preserves that variable's count if every parameter occurs either once or more than k times. In a split the target bound descends to each child. A head move on the left cannot copy an argument containing the tracked variable more than k times. The right side has no head move. A fresh probe shifts the tracked index. This is a statement about full conversion through [C019](../research/claims/C019.md).

[Multiplicity.open_obstruction](../formal/FrontierResearch/Multiplicity.lean) maps old free names to zero, leaving one free for the count. Non-injective renaming transports a proposed positive proof in the required direction. It need not reflect inequality. The counts 21 and 3 for D exclude even the identity update. Controls cover D D, the unary doubler and the erasing K example. [SpineBarrier.exclude](../formal/FrontierResearch/SpineBarrier.lean) follows the left children at each split. With no remaining argument this forces the P case. A right move retains the loop and a probe adds an argument, so all finite lists are covered. This includes words at height zero.

The reviewer required inclusion of the two modules in the exact audit, a clean replay and registered records. [9448f59](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/9448f59915dd579b73e05c0bc29e8bd491ef02ef) adds 28 entries and [the generated index](../research/INDEX.md). Both modules passed focused kernel replay and the [clean joint replay](../results/all-check.json). The exclusion endpoints depend exactly on propext and Quot.sound.

A different representation with the same pattern of answers could evade this obstruction. The proof leaves both the T,D word problem and [Q004](../research/questions/Q004.md) open.
