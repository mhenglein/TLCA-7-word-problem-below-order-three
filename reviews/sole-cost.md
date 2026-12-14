# Review of the two path bounds and the finite comparison

14 December 2026 · [issue 371](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/371) · [initial argument](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/56dc7ea23cbff2528b74ab5a11deb59e91b4bfdc/notes/2026-12-14-sole-hidden.md) · [revised argument](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/59b750f710ef6f3f6e08b4b0749ae0abe956adee/notes/2026-12-14-sole-hidden.md)

The separate read-only Codex reader initially returned **NEEDS CLARIFICATION**. The reader found no counterexample but judged six steps too compressed. The integrator revised the note and the paper. The same reader then rechecked sections 2 and 3 at [59b750f](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/59b750f710ef6f3f6e08b4b0749ae0abe956adee) and returned **PASS**.

1. The depth bound must cover every occurrence. Substitute the whole rigid input for a fresh constant. The induction includes nested applications and the removed final prefix.
2. Explicitly use the minimum of i−1 and j at positive pairs and k in the zero column. Each transition after the first reduces the lower bound by at most one. No new E is possible during the counted transitions.
3. The exceptional zero column needs c=b−1, C=Δ and H=0. The revision gives the inequalities forcing all three.
4. A bound on one chosen path alone would be insufficient. Every marker in the reached finite tree is at most one transition beyond the last opened definition. Expand all exceptional occurrences.
5. The last visit need not be a root opening of the exit. Transfer any address ending at a marker unused by a fixed finite proof, preserving avoidance at positive address lengths. Even using every exit equation misses arbitrarily large external markers.
6. Include the cost of both definitions when passing through a zero column. The factor of two fits the stated T.

The reader accepted the six repairs for the ordinary theorem. The product and projection arguments remain outside the Lean coverage of [C128](../research/claims/C128.md). See the [separate alignment review](sole-align.md).
