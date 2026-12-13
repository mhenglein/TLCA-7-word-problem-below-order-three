# Can comparison reach the constructed collisions?

13 December 2026 · [first attempt](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/98) · [ordinary review](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/109) of the [draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/e358f3327f73a57481b9b1295ccec3b79e1d47f5/notes/2026-12-13-source.md)

## First attempt

The first independent researcher suggested that g h disproves the proposed single chain of origins. The reductions of g and h add incompatible binary prefixes. The integrator pointed out that g h is closed and can count as a **single** piece in a decomposition. The researcher withdrew the counterexample. They proposed a hereditary condition but left a gap at a root contraction. Their example K C (a b), for a bare binary C and different variables a,b, shows that a reduct with few names does not control all arguments before reduction.

The [proof](../notes/2026-12-13-source.md) requires both children of each application to share the choice. It also gives the one-chain conclusion by joining finitely many paths from a common source. No bound on the number of prefixes is claimed.

## Independent check of the proof

A different reader examined the ordinary proof, including the actual tests for n = 1 and 2, the root contraction, the reflection of a path to a stack after identifying names, and the incompatible tails of g and h. They found no counterexample. They asked for a proof covering the exact output of the recursive construction. Section 4 now separates the unary atom M from the application tree D(t), expands the row and proves the grammar by induction. Section 3 states preservation of the full set of names of each label. The integrator checked the line targets against [Shift](../formal/FrontierResearch/Shift.lean#L12), [Disjoin](../formal/FrontierResearch/Disjoin.lean#L9) and [Collisions](../formal/FrontierResearch/Collisions.lean#L22). The proof also specifies the case where a contracted application itself is one tail.

One point of disagreement arose in the review. The reader initially put K C in P(K C). The integrator objected that K C is already a stack. On rechecking, the reader agreed that K C cannot belong to any P(r). Thus K C (a b) fails both alternatives and is excluded **before** the contraction. This supports the need for the stronger invariant.

The conclusion concerns weak reachability from closed words. Neither review establishes exclusion for arbitrary representatives under lambda conversion or any algorithm for reachability.
