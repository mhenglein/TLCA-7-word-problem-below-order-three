# A fresh reading of the third decision theorem

13 December 2026 · [A170](../research/approaches/A170.md) · [working paper](../output/pdf/sole.pdf)

The independent Codex reader worked from the question and [article at 8609230](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/8609230ff384afc4b65c6f15ca7409bb5f0c2832/paper/sole.tex) before any Lean or earlier reviews. The reader checked the scope against [Statman's statement](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html). Theorem 13 addresses a restricted one-letter follow-up. The two-letter result is separate.

## First reading

The reader reconstructed the first split, the bound at a partial operator, the changes at bare and non-bare inputs, the comparison clock and the finite search. In Example 14 the body height is 4. With a=R and u=R P, the old site has height 3. The heights of G(u), R G(u) and the new child are 4, 5 and 6. With M=5, J=9, L=49, the weighted site value drops from 3+4·2=11 to 5+4·1=9. The inner rank exceeds the new state's rank as claimed.

The reader found no counterexample but required three clarifications before accepting.

1. The exempt root could become a large partial. Why does it not become a new site's child? The actual contractum D(a) B(a,u) puts it on the right, and we take that child as a separate request. Lemma 15 now treats y (x x) explicitly.
2. A fixed bound on all wrapped calls is impossible. Lemma 16 now states that admissibility concerns the standalone state after removing R. Height of this state grows by at most b per step.
3. Ordinary injectivity alone does not bound proof cost. Lemma 17 now states the strict inequality for the children of an available clause. A proof on doubles either gives a cheaper direct proof or certifies a strictly cheaper comparison of stored inputs.

## Recheck

The reader accepted all three changes in [the revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/1ed2222dda76d3019eca70cff30894300c936b86) and flagged two wording points. Test 2 forbids (y y) x specifically. A compound argument containing x, as in y ((y y) (x x)), can still follow y y. A certificate has the exact cost of its proof. Only the later descent argument minimizes over certificates. The reader checked [both corrections](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/28c2aa6e6660c00e791c9167dcc995e3344694d4) and reported no remaining objection to Section 8. The reader did not build or inspect Lean. See the independent [source reading](site-formal.md).
