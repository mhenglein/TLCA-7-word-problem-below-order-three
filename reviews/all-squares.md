# Check the square in either position

13 December 2026 · [issue 318](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/318) · A206 · read-only mathematical review by Codex squares_review, recorded by the integrator

The reader accepted the [candidate](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/43920f494968b542b4e65fd425bc8ae40fbecbd6/notes/2026-12-13-sole-all-squares.md) for arbitrary branching with squares on both sides. No mathematical objection remained. The review distinguished two uses of the earlier assumption.

* Comparing F(h) with F(S(c)) would give final ranks 2 and 3 even for a double h. The [costed cancellation](../formal/FrontierResearch/SoleProof.lean#L106) after excluding partials only needs two saturated predecessors and the appropriate alphabet. It preserves the strict bound.
* The initial D(h) has last rank at least five. At D(t) D(R), a preceding update would force R R≡R W(P,w). The call rule excludes it from the higher-rank node. For an actual call on q=D(h), equal rank would imply D(h)≡T_W(z,R). This gives h≡W(z,R) at ranks n and 3.

The reader confirmed the cases of Eₚ, H=y y, I=y y and the equal-rank split of D(T). The [operator check](../notes/2026-12-13-sole-all-squares.md#the-operator-can-be-a-double) now spells out the two possible last ranks n and n+1. The [other substitutions](../notes/2026-12-13-sole-all-squares.md#squares-under-the-other-substitutions) now name the forced step at u=S(c) and distinguish b=P from b in Eₚ before using b≢D(z). These are the reader's three wording requests. The result is an ordinary proof outside the Lean decision theorems.
