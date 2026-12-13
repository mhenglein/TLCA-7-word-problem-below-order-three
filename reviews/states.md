# Independent checks of finite failure relations

13 December 2026 · [A024](../research/approaches/A024.md) · [issue 69](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/69)

These were two separate read-only investigations. The integrator supplied the C K versus K K candidate to both for adversarial checking. They checked it independently. The agent reports are summarized here. Neither reader ran a build or verified the Python code.

## Construction and verification

The [construction reader](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/71) checked [the initial verifier](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/7c9d3024904d2e3283ea36e745d8ee826c26c5d9/notes/2026-12-13-states.md). Verdict on C020: pass. The reader checked both directions of the triple, head and complement constructions, the product and the case of a finite literal list. The qualifications were to retain the correlation of a word with its shift and to close head steps only under common trailing arguments. A finite set up to renaming is not automatically a finite literal list. The note includes these restrictions.

The reader initially found no obstruction on the growing or recursive cases. After receiving the two-word example, the reader verified both normal forms, the simultaneous shift, the two independent choices of index distance and offset, and the contradiction at equal colors. The reader suggested keeping exact index information. That suggestion needs to cover applications as well.

## Obstruction

The [counterexample reader](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/70) checked the unequal projections and the first two stages of the argument. The reader obtained an earlier contradiction. Every descending pair of indices already forces the pair of corresponding applications of K. Repeated states of those applications would force a forbidden self-comparison. The reader used reflexivity of the comparison system. Section 5 now gives a direct test of that diagonal by opening and taking two head steps instead. The reader's displayed reduction of K K included a redundant arrow expanding the abbreviation K. The normal form itself was correct.

Both readers concurred on refutation of Q001. No claim of a decision procedure or of undecidability was reviewed. The separate formal review is tracked by [issue 74](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/74).
