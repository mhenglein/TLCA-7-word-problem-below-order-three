# Reading the proof of shorter left factors

14 December 2026 · [issue 325](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/325) · A213 · independent read-only review by Codex unpack_review, recorded by the integrator

**Accepted.** The reader checked the [candidate at 5bfc1cc](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5bfc1ccd15937bbc7d84b4784f04d91352dce461/notes/2026-12-13-sole-factors.md) relative to the earlier full conversion results. This reading involved no builds.

* At rank at least three the chosen saturated operator is strictly shorter, including when a partial fires. If the unknown presentation also fires, the strictly increased final rank selects the recursive branch. The rank-two case has operator R and is separate.
* On the spine y V₁ … V_d every required suffix rank follows from the two parameter ranks. The repeated extractions reduce height by at least d. The [collision](../research/claims/C091.md) verifies why a separate bare test matters in greater depth.
* The two controls at G=(x x) y produce the same candidate. In the negative case equality would contradict [SoleOrigin.no](../formal/FrontierResearch/SoleOrigin.lean#L164). The calls with right inputs Fⁱ(P) show that the right factors need not admit any finite cover.

The reader requested explicit use of the saturated-operator hypothesis and a qualification on uniqueness. The [revised definition](../notes/2026-12-13-sole-factors.md#what-is-visible-at-a-product) requires the operator itself to be an application whose own operator is non-bare. Rank at least two is necessary. The reader's shorthand could suggest that it suffices. The partial P R also has rank two, so the integrator retained the stronger syntactic condition and added both examples. Uniqueness is stated only for presentations with a saturated operator in the rank-at-least-three case.

The reader confirmed that the remaining comparison is a full equality test. [C112](../research/claims/C112.md) gives no decision for it.

The reader rechecked the explicit definition, both examples and the restricted uniqueness assertion. No objection remained.
