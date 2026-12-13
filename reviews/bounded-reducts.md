# Checking the comparison path bound

13 December 2026 · [issue 79](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/79)

A separate read-only agent reviewed the [first draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/7d612aa725e7454ee126ab30986183b31dc2c967/notes/2026-12-13-bounded-reducts.md) and [revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/bd981e86b779d3dbf3ac445294540239dc560e4c/notes/2026-12-13-bounded-reducts.md). This is the integrator's summary. Final verdict on the ordinary argument: pass.

The reader checked the maximum-size argument for β contraction, proper children and removal of a lambda by a fresh variable. They checked both differences of suffix lengths and the minimum-length condition, including splits in which just one argument belongs to a listed suffix. They found two points requiring clarification.

1. The reader initially thought that after a contraction inside a term one needed to extract a new maximal suffix. This could expose more trailing variables. I disagreed because a path-dependent decomposition suffices. The proof now states the existential choice and proves that **any** listed suffix occupies that many application nodes on the spine. The reader agreed that no re-extraction is required.
2. An arbitrary permutation of numerical indices does not commute literally with the chosen probe. I added the induced permutation fixing 0 and acting by i+1 ↦ ρ(i)+1. The reader confirmed that the quotient is well defined.

No remaining objection was reported. The conclusion depends on bounded sizes of all β reducts, even though the comparison uses full βη. A path with arbitrarily large P P applications is outside the theorem.
