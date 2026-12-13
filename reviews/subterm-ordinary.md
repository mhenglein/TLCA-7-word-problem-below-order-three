# Independent review of nested calls

13 December 2026 · [issue 301](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/301) · A189 · read-only mathematical review by Codex subterm_read, recorded by the integrator

The [first reading](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/96bcb0d8a70e0fb5812c13df14631b823950d6a8/notes/2026-12-13-sole-subterm.md) confirmed the strict decrease after the first split. A common cancellation keeps the strict bound. Reversing an equality does not change its cost. The reader recovered all three ways to restart or follow a child and confirmed both counterexamples, but withheld an unconditional verdict on the first version.

* The [definitions](../notes/2026-12-13-sole-subterm.md#statement) now specify the child relation, expanded height and δ(V)≤b. The note makes the occurrence C(A) in B explicit before applying test 1. In the application case the path to Y lies in some child Xᵢ and Yᵢ is strictly below Xᵢ even when Xᵢ=Y.
* The comparison includes all equal-rank iterates at ranks up to L even for unequal initial ranks.
* The reader objected to a possible bound b on a non-call with a bare last argument. In the original, b on this branch applied to pieces free of d. The [clarification](../notes/2026-12-13-sole-subterm.md#why-the-domain-suffices) spells out h(B(a,P))≤L because h(a)≤M. The smaller whole-word bound b applies at B(P,P). Here the first input is bare too, D(P) is partial, and no use of the marking test is justified.

On recheck the reader accepted the mathematical repairs and suggested one wording refinement. Each C(V) is a full application R V[s] with a partial operator R. Only the full application is saturated. The note now says this explicitly. Both failure examples concern the method. The reading covered the ordinary argument. The later [formal review](subterm-formal.md) covers the new separation theorem.
