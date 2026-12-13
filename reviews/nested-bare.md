# Review of the branching comparison

13 December 2026 · [issue 313](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/313) · A201 · independent mathematical reading by Codex branch_test, recorded by the integrator

The reader checked the [candidate at f42314a](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/f42314a0fc91be9f908bd5c440a8836b605d604d/notes/2026-12-13-sole-nested-bare.md). The first assessment was conditional. The reader reconstructed the three exclusions, including the p+3 against p+5 comparison when W is a node. At a double D(T), the comparison T≡B(z,u) comes first. Only then must a partial u fire. The reader also checked both outcomes for W=N(U,U).

## Cost and cancellation

The reader requested a named cancellation theorem and evidence that the cost drops. There are two different uses.

* In [exclusions 1 and 2](../notes/2026-12-13-sole-nested-bare.md#three-exclusions) only inequality is at stake. The second conjunct of [SoleCancel.cancellation](../formal/FrontierResearch/SoleCancel.lean#L340) at final rank p+2 recovers the argument. The induction is on the number of last arguments before reaching P. Neither cancellation nor the general operator theorem states a cost bound.
* In [rule 4](../notes/2026-12-13-sole-nested-bare.md#the-special-comparison), two fired operators give a proof on doubles and a proof on the new final arguments. Both have strictly lower cost than the initial direct proof. [SoleCancel.paired](../formal/FrontierResearch/SoleCancel.lean#L44) applies again to each. At least one operator is saturated in each application and the final ranks agree. This forces the first alternative, which explicitly gives cheaper direct proofs. The revised text names the index and the strict inequality.

## Ordinary vertices

The reader asked that D(T) and B(T,v) not be presumed to satisfy the ordinary height bounds. The [revised proof](../notes/2026-12-13-sole-nested-bare.md#closing-the-finite-comparison) keeps them symbolic and traces the literal opposing subtrees in rules 2–4. The terminal pair uses the original D(a₀) and a subtree. Returning that pair does not itself lower the cost. The earlier descent from S(T_W(a₀,P)) already lowered it. The revised text also specifies that sort V is claimed for translations of the unexpanded N-subtrees. Inserted C terms have sort G.

**Recheck.** The reader accepted the distinction between equality and strict proof cost, the tree convention, and the precise ordinary premises. The reader also suggested naming the two lemmas at the entry to the special comparison. The final text cites SoleProof.partials and SoleCancel.paired there. This is a review of ordinary mathematics. No new Lean program or general decision is claimed.
