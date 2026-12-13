# Independent reading of the rank cutoff

13 December 2026 · [issue 294](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/294) · A182 · read-only mathematical review by Codex rank_reader, recorded by the integrator

The reader reconstructed the comparison from [the pinned proof](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/6ab57cb40802506eb717f849bc58ba3232d4fd5f/notes/2026-12-13-sole-square-call.md) and the earlier Lean results. A common rank above L forces two positive times. Each last predecessor is saturated, since a bare or partial predecessor produces height at most M+b. Thus [costed cancellation](../formal/FrontierResearch/SoleProof.lean#L106) applies and the two times decrease. The reader checked the bound on inserted V(s), the bare exception, and the example at left depth ℓ+1. That example breaks the proposed bound alone.

## Two objections and the recheck

The reader asked how the algorithm handles a partial proof yielding only a cheaper proof on doubles. The finite set need not contain the double of the child of an arbitrary partial. Requiring such closure would leave a gap. The [revised comparison](../notes/2026-12-13-sole-square-call.md#finite-comparison) defines a certificate at one pair with two possible proofs. Either kind of proof on a,c suffices for the induction on a,c. Only these subtrees enter the search from S(a),S(c). For a certificate on doubles the [paired split](../formal/FrontierResearch/SoleCancel.lean#L44) gives a cheaper direct proof or, for partials, a cheaper certificate on the stored pair. These are the cases of [the earlier induction](../formal/FrontierResearch/SoleSiteGraph.lean#L115). This argument does not extend the domain theorem in that file.

The reader rechecked the amendment and agreed that no extra search vertices are needed for these certificates. The actual child D(a) produced by firing a non-call is a different matter. We made the case a=P P explicit. Its square R a is a call with state height and rank at most M. The reader confirmed this check.

**Verdict.** Accepted after clarification as an ordinary proof. The comparison with this particular cutoff has no Lean implementation.
