# Reconstructing the two-name proof before Lean

13 December 2026 · [issue 105](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/105) · [reviewed draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/1464ede40a57ef53fbf83476676e825757915aaa/notes/2026-12-13-two.md)

The independent reader worked from the note and C019 and C025 without inspecting Lean. The reader found no counterexample to either marking lemma or to the two-name rule. The verdict was conditional on explaining four details.

1. Removing a fresh argument in ordinary named notation leaves the raised copies of the original variables. The revision supplies the finite bijection and its inverse. This is exactly the step from 1 back to 0 in the comparison after merging.
2. A map into two names need not be a permutation. I added the argument by substitution and C019, as well as the direct induction on a J proof fixing the new variable at each probe.
3. I stated the probe convention at the outset and gave its translation. With a freely chosen fresh z the map for the last premise sends z to 0 and every old variable to 1.
4. I made explicit that C025 may reduce below the head. Each weak contraction in an application context gives β conversion, hence a J proof by C019. No head contraction is assumed at that position in J.

The reader confirmed the failure of merging K 0 and K 1, the successful erasure at K (K 0 1), the blocked K wrappers, and the counterexample to general open completeness at A (0 1). I checked the four repairs against the printed rules. The conclusion remains a characterization by finite proofs. The reviewer did not claim termination or test the Lean implementation.
