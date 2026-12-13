# Independent reconstruction of the nested-call argument

13 December 2026 · [A178](../research/approaches/A178.md) · [revision 207c757](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/207c7570589aae6e6a5c089a55722e98ec33d8c6/notes/2026-12-13-sole-frozen.md)

The independent mathematical reader worked from the ordinary argument before the new Lean proof. The reader confirmed the following points.

* Every substituted G has a saturated operator at each joining fork. Its base D(a) u is saturated. Duplication by the grammar adds no new site at a join.
* In a non-call expansion a partial u has height at most M. The outer application in B(a,u) then has stored input of height below M and saturated argument of height at most L. A saturated u does not produce that site.
* The compressed state at step i has height at most h(s)+ib. It contains copies of the original R s, with unchanged bounds. After the initial state only the first update of P can be partial. The clock 4L+2b+1 and total height L+Nb suffice.
* The prior certificate argument applies once a strictly cheaper state comparison is available. The proof assumes neither normalization nor a decision for weak rewriting.

The reader requested a distinction between head steps that can and cannot multiply marked redexes, as well as a precise reference for strict descent. The [revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/f35296d5d8b762071e155a02da9fa1a69bb0dccf) separates two cases. A marked head redex has no marks below it, by pairwise disjointness. Removing that mark strictly decreases their number. An unmarked head can duplicate marks in supplied arguments. This case uses the smaller derivation, regardless of the new count. [SoleProof.calls](../formal/FrontierResearch/SoleProof.lean#L134) supplies [Less n](../formal/FrontierResearch/SoleProof.lean#L56). The reader rechecked the diff, confirmed both clarifications and reported no remaining objection within the reviewed scope.

The [independent formal reading](site-transfer.md) addresses the cost lemma alone. There is no Lean decision theorem for the nested grammar in this release.
