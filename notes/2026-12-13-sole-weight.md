# A decreasing weight for y (x^m z)

13 December 2026 · [A158](../research/approaches/A158.md) · [ordinary proof, independently reviewed](../reviews/edge-weight.md)

**Claim.** Fix P x y = (x x) B(x,y), with B(x,y)=y (x^m z), m≥1 and z either x or y. Write x^0 t=t and x^(i+1) t=x (x^i t). One procedure decides unrestricted βη equality of any two closed words over this P, uniformly in both parameters.

Write R=P P, S(a)=P a, D(a)=a a and F(u)=B(P,u). Use [the previous paper](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/200cee47331e9cee14e6a052d25677b4d2ec52fc/paper/sole.tex), Sections 2–4, for the rank r, the invariant classes (bare P, partial S(a), saturated), cancellation at equal final ranks and the exact test at any matched pair of times. All apply since the update starts with y at positive depth. They are full-conversion results. This proof does not need a cost estimate on their derivations.

## Algorithm

Reject unequal ranks or different classes of the whole words. For calls, test the states themselves only after alignment. Accept identical trees. Compare partials by comparing their arguments. To compare saturated words of common rank k there are three cases.

1. When k=2 both are calls R u, R v. At equal state ranks compare u and v. Otherwise proceed as in the next section.
2. For k>2, if both operators are saturated, split into the two child comparisons. If both are partial the unexpanded split also suffices. Indeed such words are P a u and P c v with a,c non-bare. Take a root step on each. The operators D(a), D(c) are saturated. Equality implies B(a,u) ≡ B(c,v). The update on P is partial and the update on any non-bare argument is saturated. If u and v are bare, both have rank zero. Otherwise both are non-bare and their ranks agree because each update adds one. Apply [cancellation](../research/claims/C088.md) to the original applications P a u and P c v at these equal final ranks. The converse is congruence.
3. Otherwise compare P a u against h v with a non-bare and h saturated, interchanging sides as necessary. Step on the left. The resulting operators are both saturated. Compare D(a) with h and B(a,u) with v. Before recurring, reject if the latter two words have different classes or ranks.

## Aligning calls

The state F(P) is S^(m+1)(P), partial of rank m+1. For non-bare u, F(u) is saturated of rank r(u)+1. Its final argument is S^m(P) or S^m(u), a partial. The positive ranks therefore increase by one thereafter.

* If both states are non-bare, advance only the lower-ranked one to the higher rank.
* If one state is P and the other has rank below m+1, advance P once and the other to rank m+1. Reject, since the first result is partial and the second saturated.
* If one is P and the other has rank at least m+1, advance P alone to that rank.

In every case there is an explicit pair of matching ranks. [SoleCancel.meeting](../formal/FrontierResearch/SoleCancel.lean#L287) says that equality of the calls is exactly equality of those states. Reject a class mismatch before making any recursive request.

## Weight and descent

Let N=16(m+1), W(i)=N^i. Assign a positive charge at each application w=l v as follows.

* For a partial, charge 1.
* For a saturated word, charge W(r(w)). Add 2W(r(v)) if v is saturated.

Give P weight zero and each application the charge at its root plus the larger of its two child weights. Denote this heaviest-path weight by H. Use the sum of the weights of the compared words. Passing to proper children strictly decreases each weight. This handles partials, equal state ranks and all unexpanded splits.

**Calls at unequal ranks.** Except for the mismatch already rejected, at most one state advances. Let d be the target rank. If the result is partial then the only advance was from P to F(P), of weight m+1. This is less than the charge W(2) on the source call R P.

If the result is saturated, the unchanged state must be saturated or the algorithm has already rejected. Its call therefore has a charge of at least 2W(d) beyond the cost of the state itself. Each step from a non-bare state to rank j increases H by at most W(j)+m. Indeed the new last argument is partial and has weight at most the old weight plus m. The possible initial step from P costs only m+1. All j are distinct and at most d. Therefore the total increase is at most

    m+1 + sum(j=2..d) (W(j)+m) < 2W(d).

For detail, W(j)≥N and m<N/16, so the sum is at most (17/16) W(d) N/(N−1). Also m+1=N/16≤W(d)/16. This proves strict descent, including a jump from a bare state.

**The forced step of case 3.** We have r(a)=k−2≥1. The root of D(a) costs at most W(k−1)+2W(k−2)<W(k), so the left comparison decreases. For the right comparison put s=r(u), d=r(v). The parent on the left charges at least W(k). The parent on the right charges at least W(k), plus 2W(d) when v is saturated. Put Z=a if z=x, Z=u otherwise.

Inside a^m Z all m new roots have rank k−1. Each contributes W(k−1). The m−1 outer nodes each add at most 2W(k−1) for their last argument. The innermost adds at most 2W(r(Z)). Thus the total is at most (3m−2)W(k−1)+2W(r(Z)). If Z=a, then r(Z)=k−2 and the total is at most 3m W(k−1), even when s=0. If Z=u, then r(Z)=s. Both cases give the bound 3m W(k−1)+2W(s). Their leaves are copies of a and possibly u.

If u=P, then B(a,u) is partial with charge 1. The added weight is at most 1+3m W(k−1)+2, less than W(k). If u is non-bare, the test has guaranteed a saturated v of rank d=s+1. The new root costs at most W(d)+2W(k−1). Including the inner chain, the total added to max(H(a),H(u)) is at most

    W(d)+(3m+2)W(k−1)+2W(s) < W(k)+2W(d).

The two old parents together pay strictly more. Only one copy of a or u is counted on any path. This proves strict descent of the sum in the last case.

Every branch terminates. The local equivalences prove both directions by induction on the weight. In particular the test concerns all input trees, not a bounded collection of heights. The estimate uses the fact that x^m z is a single chain of non-bare operators after a noncore step. More general updates are not covered.
