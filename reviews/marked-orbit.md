# Failure of a marked word in a nonerasing context

13 December 2026 · [issue 111](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/111) · [reviewed note](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/c8723554b51ad276d1eb4a641465e37bc8e89dd6/notes/2026-12-13-marked-orbit.md)

The independent reader found no counterexample in a static reading of the argument against [Erasure](../formal/FrontierResearch/Erasure.lean). They checked in particular the case where the operator C x of a saturated binary application is one failed leaf. The split rule forces x to fail too, and C must use x. Even if C discards the new right argument, at least one failed piece survives.

The reader traced the finite proof on R t until a split. They asked for the exact status of P and the readiness check at every iterate. [Section 2](../notes/2026-12-13-marked-orbit.md#2-the-apparently-unbounded-iteration) now says explicitly that P is a proper binary atom and the same unready outer application recurs. The reader also checked both directions of the K and I control, including determinization by subsets.

A context with extra erasers can make a failed argument disappear, as in K 1 0. One automaton for all inputs is a stronger requirement than one certificate per failure. The result does not decide the marked test on the original arbitrary argument or the question of equality of two recursive calls.
