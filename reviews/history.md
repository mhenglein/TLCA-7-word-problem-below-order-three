# Independent reconstruction of the output criterion

13 December 2026 · [issue 122](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/122) · [reviewed ordinary proof](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/0981f1e1745fe84e633b52589d8ccb8e83a86eba/notes/2026-12-13-history.md)

The reader checked the original TLCA statement and RTA 96. They reconstructed the proof before reading a formalization, taking [the four-rule theorem](../research/claims/C019.md) as an input. They found no gap in the stated result.

* Calls stay saturated, forcing a split in every finite proof after any initial head steps. If the partial R agrees with a call then the last output must return its input.
* Otherwise, a split of just one empty list would equate R with a call. Induction on the proof reconstructs the states and lists even if splits and steps alternate.
* A nonempty block forces equal counts by length. Empty blocks allow different counts. A final y in the constant update example admits η contraction, whereas a final x does not give that contraction.

The integrator made prefix cancellation explicit and added an equivalent test of the exceptional case using the prefix on a variable and on P. The main result uses only the implication checked by the reader. The theorem concerns a shared recursive binary head. Deciding all remaining state comparisons is a different problem.
