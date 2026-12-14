# Formal reading of the one-sided call criterion

13 December 2026 · [issue 320](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/320) · A208 · independent read-only audit by Codex origin_read_again, recorded by the integrator

**Accepted within its conditional scope.** The reader inspected [the source at 7ef9816](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/7ef98160fb3e8575f7c053b14b91848af0186e08/formal/FrontierResearch/SoleOrigin.lean) and the imported definitions. There was no semantic objection. The read-only review did not run the checker. [A209](../research/approaches/A209.md) records the separate build.

* [The update](../formal/FrontierResearch/SoleOrigin.lean#L8) is the application y G for an arbitrary body G. The closed trees use only the resulting letter. Rank invariance is applied with alphabet evidence throughout. The source judgment `Lambda.Convert` includes contextual β and η, symmetry and transitivity. Completeness of traces and soundness bridge [criterion](../formal/FrontierResearch/SoleOrigin.lean#L93) to this full relation.
* [Initial](../formal/FrontierResearch/SoleOrigin.lean#L11) excludes all closed predecessors modulo conversion. It is an unbounded proposition. There is no hidden test or available decision of this condition in the module.
* [Forced](../formal/FrontierResearch/SoleOrigin.lean#L74) takes a counted proof at n and produces a residual proof at some index strictly below n. [Cancellation](../formal/FrontierResearch/SoleOrigin.lean#L34) preserves the strict budget. If the first time is zero and the second is positive, initiality fails. Rank then fixes the left time. The reverse implication uses `empty_iff` with that difference and zero.
* For G=(x x) U the [last rank lemma](../formal/FrontierResearch/SoleOrigin.lean#L112) forces 2 or 3. [Fresh](../formal/FrontierResearch/SoleOrigin.lean#L137) uses a saturated operator and excludes both ranks. [Double](../formal/FrontierResearch/SoleOrigin.lean#L143) is a concrete consequence.
* The [controls](../formal/FrontierResearch/SoleOrigin.lean#L157) are inhabited for every U. One step equates the calls at state ranks 5 and 6. The call on the rank-5 double differs from the call on its rank-4 source. Reversing the positive example violates the rank inequality without initiality.

This validates [C111](../research/claims/C111.md). It gives no general decision procedure for one fixed letter. The ordinary decisions using the lemma have separate reviews.
