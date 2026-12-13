# Checking recovery under arbitrary unary updates

13 December 2026 · [reviewed note](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/905151055fc052e2ade11a46ed2aaf27bd403fd6/notes/2026-12-13-shape-recovery.md)

## The original obstruction

The reader for [issue 128](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/128) recovered the index of a partial with a bare stored argument by testing with a fresh variable. For the self-application of two such partials the reader reached the comparison Cⁿ(A(L)) versus Cⁿ(B(M)). Cancelling the arbitrary shape Cⁿ at this point would assume part of the desired conclusion. The reader did not claim a proof. The integrator used this specific case to develop the least-height argument of [Section 3](../notes/2026-12-13-shape-recovery.md#3-disjoint-sets-of-trees-for-two-partials-with-the-same-stored-argument).

## Review of the completed argument

The independent reader for [issue 133](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/133) accepted the restricted result. In the non-bare case the two designated final arguments stay in place until the next split. For a bare stored word the proof can follow the left premises while both counts are positive. A split with a single positive count is impossible. Finiteness forces a state comparison at zero remaining counts. In each case the shorter proof is an actual subproof. The exceptional case with a bare generator and two supplied arguments reduces to the identity update of C041, without using the desired cancellation theorem.

The reader asked for the use of C041 to be explicit in the one-argument case of two partials. The integrator added the comparison after C041 and also spelled out the direct application of Section 3 to the entire two trees after replacing the stored argument by an equivalent word. No further mathematical objection was recorded. This is an ordinary proof, with no general decision claim.
