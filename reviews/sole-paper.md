# Reading the one-letter working paper before Lean

13 December 2026 · [issue 247](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/247) · internal blind reconstruction by a separate Codex reader, recorded by the integrator.

The reader consulted [the original](https://tlca.di.unito.it/opltlca/problem7.pdf) first. The initial source was [e911d07](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/e911d07/paper/sole.tex). The matching initial PDF had SHA-256 `4c16b56c867bbd3cc18f02d57ef425c9120a2f863caccc2fa0bdc33c820c07d5`. No Lean files or other reviews were used. The reader reconstructed rank invariance, the three closed classes, splitting, the two partial alternatives, core meetings, cancellation, the doubling example, the bounded vertices and path termination.

The reader challenged the partial proof for divergent inputs, the possible identification of P with a free rank-zero variable, and the meaning of a substitution shape. Admitting a fixed leaf as in P w could produce unbounded partials. The reader also asked where arbitrary reductions under binders are covered and why presplitting large requests bounds stored pairs.

The revised [paper](../paper/sole.tex) spells out the split after the fresh test and the rank-zero case, restricts the graph to closed inputs, makes every leaf of T a placeholder, cites [the trace theorem](../research/claims/C019.md) and explains how to split before storage. On rereading the source the reader accepted those clarifications. Remaining concerns were the terse cancellation proof and the possibly infinite closure. The final revision adds the shape induction and explicitly allows an infinite class of words before preparation. The clean typeset version has five pages.

The reader relied on the cited trace theorem without reviewing that companion proof. Its [separate review](traces.md) and the [formal audit](sole-formal.md) cover this dependency. The reader's characterization of the whole original problem as open is superseded by [the two-letter theorem](../research/claims/C081.md). The restricted paper alone cannot settle it. No external peer review is implied.
