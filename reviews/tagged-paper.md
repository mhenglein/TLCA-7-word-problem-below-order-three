# Reconstructing the decision proof from the paper

13 December 2026 · [issue 131](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/131)

A fresh reader consulted the original TLCA and RTA statements and [the first paper draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/36f5404d9bfcdb0d882af69181b9a0d92b22bc96/paper/tagged.tex) before any code or research notes. They reconstructed the call equation, the common-count witness, the shape tests and the noncircular recovery of a word from its diagonal. They also checked the example with the final atom removed and the K,I boundary.

The reader objected that subtracting a common positive exponent leaves the sum of base sizes unchanged. They requested a precise distinction between finite normalization and recursive comparison, the case where D²(Pᵣ) retains a whole base, and an explicit statement of the dependency on the four-rule theorem.

The [second reading](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/64e5c43a876e8ce45d4ab29bbecf0505aaa3823c/paper/tagged.tex) accepted the revised statement on page 1 and pseudocode on page 4. The reader regarded the termination objection as resolved. The reader then requested two precision edits. Page 4 now says that subtracting d uses the one-step lemma d times and distinguishes the weak bound at a positive exponent from strict descent at zero. Neither step changes the comparator.

The reader did no formal audit. The integrator checked every target of the paper's links against the pinned revision 5ada4b0. Its formal tree is identical to the one in [the verified checkout](../results/tagged-check.json). The [separate formal review](tagged-formal.md) covers the Lean definitions and proof. The result is restricted to the binary family of the paper.
