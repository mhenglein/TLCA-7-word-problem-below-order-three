# Formal reading of the growing-prefix decision

13 December 2026 · [issue 265](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/265) · independent internal Codex source review at [1ecb2d7](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/1ecb2d7f8275602cf07e39666b125e6ae4e034a0), recorded by the integrator

**Verdict.** No substantive objection to [C090](../research/claims/C090.md). The reader checked that [correct](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/1ecb2d7f8275602cf07e39666b125e6ae4e034a0/formal/FrontierResearch/SoleEdgeDecide.lean#L99) quantifies over every natural m and arbitrary closed finite trees over the specified atom. In particular m=0 is permitted. The raw body uses m nested copies of y around x, followed by the final y in the update. The conclusion uses unrestricted βη equality of the translated closed words.

The review covered the following points.

* [SoleTower](../formal/FrontierResearch/SoleTower.lean) removes the square and partial prefix at the stated ranks and strictly reduces proof cost in the two-bare case. The separate collision argument excludes the premise needed for a simultaneous step with a non-bare ending.
* [SoleEdge](../formal/FrontierResearch/SoleEdge.lean) gives the rank and height bounds of the permitted requests. [The new completeness proof](../formal/FrontierResearch/SoleEdgeDecide.lean) supplies them at each necessary step. The zero case reuses the original request. The positive and negative controls test genuine growth and the missing prefixes.
* Comparing with [200cee4](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/200cee47331e9cee14e6a052d25677b4d2ec52fc), the shared Domain proof preserves the needed closure and the condition on proofs of vertices already on the path. No proof placeholders or explicit axioms were found.

The reader flagged that the earlier sole-check receipt at f2178d6 predates all three new modules. We keep that historical receipt. Evidence here is the [new combined replay](../results/edge-check.json) at the exact reviewed revision. The reader did not run a second build. The integrator checked all 674 revision hashes and confirmed the old 1,659 declarations retain the same axiom sets. This reading does not cover [A155](../research/approaches/A155.md).
