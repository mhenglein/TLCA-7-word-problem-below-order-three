# Reconstructing the decision with two finite cutoffs

14 December 2026 · [issue 418](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/418) · [paper revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/1051cc91f53f4c0882a5241158dd755b96520047/paper/length.tex)

[Statman's problem](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html) precede this reading. The assignment excludes Lean, source notes and previous reviews. It asks for the product calculation, alignment with both exceptional bands, the walk from a growing unary name, use of different parameters, the finite comparison bound and the example beyond the theorem.

The fresh reader first identified the mixed βη question with order counting supplied arguments, including the order-two eraser K. The article gives a decision for a specified single-letter subfamily. Its assumptions are stricter than the original mixed problem and the general question of one fixed binary letter. The separate negative result in the main paper uses two fixed letters.

The reader confirmed that the final star is needed in the short lengths, including lengths two and one at d=3. The unary path at d=t=3 is right, 3k left, right and p−1 left. The reader regarded the products, exactness and frame argument as ordinary proofs with details depending on the cited results. Lean checks the indicated transfer and abstract lemmas only.

## Offset objection

The reader objected that with d=t=3 and a=3i−3 the required offset a+d−1 is 3i−1. There is no constant at that position. The reader also asked for the M=0 case.

The offset observation is correct. Its implication goes the other way. A **hypothetical** match at a to E_s would force a run starting d−1 later, since this is where the sequence from E_s reaches F_s. By alignment that position must be a constant. The only candidate strictly between the starting constant and the second following one is at di−2. Thus 3i−1 immediately rules out the proposed match. Only when a+d−1=di−2 do we need to compare the two run lengths, forcing s=i. The first observation at the original offset a is then compared to the first observation at E_i, since these are the two roots in the hypothetical equality. The [revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/720e5bb569f118931a1dd8a67ac96b1399ca9691) spells out this interval, including the endpoint, and states that M=0 has no E exceptions.

**Recheck.** The same reader confirmed that the endpoint is impossible, the sole surviving offset is (i−1)d−1 and that term must be compared with the root of E_i. The reader also confirmed the empty band and coincidence of the two right-turn cases at d=3. No concrete defect remained on pages 5–6. The broader mathematical assessment above remains distinct from the formal checks. See also the [constant](sole-growth.md), [unary](sole-relative.md) and [Lean](relative-length.md) readings.
