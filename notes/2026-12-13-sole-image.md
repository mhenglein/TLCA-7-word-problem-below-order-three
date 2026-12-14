# One image predicate suffices for the whole y G family

13 December 2026 · [A214](../research/approaches/A214.md) · ordinary proof · [independent reading](../reviews/sole-image.md)

Fix any tree G(x,y) and a single binary letter

    P x y=(x x) B(x,y),       B(a,w)=w G(a,w).

Use closed P-trees and full untyped βη conversion ≡. Write S(a)=P a, D(a)=a a, R=P P and F(w)=B(P,w). Let

    M(a,t)   mean   ∃ closed w, t ≡ B(a,w).

**Theorem.** For this fixed P, deciding conversion is equivalent to deciding M uniformly in both inputs. More precisely,

* One instance of M reduces effectively to one conversion.
* Every conversion reduces effectively to a constant truth value or a finite conjunction of instances of M. Each query has both input heights strictly below the larger original height. The entire list is computed before any answers are needed.

The reductions are uniform in G. In particular the second reduction makes no promise that its inputs normalize. Knowing M just at a=P would omit some of the queries. We do not decide M in general.

## Recover the argument

Use the [rank, height and factor algorithm](2026-12-13-sole-factors.md). An application and a bare word are never equal. Partial and saturated words are separated. Put p(a,t)=P for bare or partial t. When t is saturated, put

    p(a,t)=L(t,m),    m=rank of G evaluated at ranks r(a) and r(t)−1.

This is a calculation on trees. Whenever t≡B(a,w), we have p(a,t)≡w. Indeed B(a,P) is partial and B(a,w) is saturated for non-bare w. In the latter case r(t)=r(w)+1 and m is the rank of the last argument of B(a,w). Apply the left factor theorem. For t an application, p(a,t) has height strictly below that of t. Consequently

    M(a,t)    iff    t ≡ B(a,p(a,t)).

The implication from right to left uses p(a,t) as witness. This works even for bare t, when both sides are false. In particular, B(a,·) is injective on conversion classes. Two inputs giving the same t both equal the same p(a,t). This use of a one-step left spine matters. The [bare collision](../research/claims/C091.md) precludes this assertion for arbitrary left depths.

## Reduce any pair to image tests

Work by induction on the larger height. Reject differing ranks or classes. Accept two bare words. For two partials compare the stored words by [cancellation of P](../formal/FrontierResearch/SoleCancel.lean#L219). It remains to treat saturated words of equal rank.

**Above rank two.** Each operator is saturated or S(a) for non-bare a. At this whole rank above two, two saturated operators allow a [literal split](2026-12-13-sole-cancel.md#first-splits), so compare the two pairs of children. Two partial operators also allow this split. Indeed

    S(a) u ≡ S(c) v    iff    D(a) ≡ D(c)  and  B(a,u) ≡ B(c,v).

Take one step on each side and split the two saturated operators. [Diagonal cancellation](../formal/FrontierResearch/SoleCancel.lean#L87) gives a≡c. Congruence and the injectivity just proved give u≡v. Conversely congruence suffices.

For the remaining case, let h be saturated and a non-bare. Then

    S(a) u ≡ h v    iff    D(a) ≡ h  and  M(a,v)  and  u ≡ p(a,v).

One root step and a literal split leave D(a)≡h and B(a,u)≡v. The latter is exactly the last two conditions by recovery and congruence. The case v=P may be rejected at once. The height of D(a) equals that of the original operator S(a). Thus every new comparison and the image query have smaller maximum height. This handles the forced step even when B(a,u) itself would be very large.

**Rank two.** The pair must be R u, R v. By the [call theorem](../research/claims/C086.md), equality is equivalent to a meeting Fⁱ(u)≡Fʲ(v). Cancel common steps by injectivity of F. Rank increases strictly under F, including at the bare state. Hence if the ranks agree, compare the states themselves. When r(u)<r(v),

    R u ≡ R v    iff    M(P,v)  and  R u ≡ R p(P,v).

Indeed after cancellation a positive advance of u must equal v. Thus v has a predecessor and R v≡R p(P,v). Conversely the image test guarantees this last equality by a root step and congruence. Reverse the roles for r(u)>r(v).

Generate this list of tests by replacing the higher-rank state with its computed candidate whenever ranks differ. Every replacement strictly decreases the sum of the two **state heights**, even if a test would return false. The replaced state cannot be bare. This is an inner induction. The height of the whole wrapped call can stay fixed, as it does when R R becomes R P. Do not assume that rank decreases by exactly one on going backwards. If the new ranks reverse the inequality, continue from the other side. The final state comparison and all image queries use only words shorter than the larger original call. Thus the outer induction applies. This proves the theorem without using any oracle answers to choose a branch.

## Examples and limit

* A jump at the bare state occurs for G=x x. Here F(P)=P R has rank two. In comparing R R with R (P R), the higher state P R gives predecessor P, skipping rank one. The test M(P,P R) is true. The other state R now has higher rank, but M(P,R) is false since the only partial image is P R. The calls differ.
* For the same G and any non-bare a, S(a) P and D(a) (P D(a)) are equal. The mixed rule asks for M(a,P D(a)), whose witness is P. The [pair with opposite answers](2026-12-13-sole-factors.md#the-remaining-test-is-real) for G=(x x) y shows that ranks alone cannot answer M.
* Composing the reductions can loop even if the other comparisons are identities. Take G=y y and t=R R. Then p(P,t)=R and F(R)=R t. The image test M(P,t) asks for t≡R t. These are the calls R R and R t. Since the states have ranks one and two, the second reduction asks for **M(P,t) itself** and R R≡R R.

  In fact the repeated test is false. Suppose t≡R t. By [trace completeness](../research/claims/C019.md) and [counting](../formal/FrontierResearch/SoleProof.lean#L25) choose a proof of least cost. The [first split](../formal/FrontierResearch/SoleProof.lean#L62) follows two sequences of [call steps](../formal/FrontierResearch/SoleProof.lean#L96). Thus we get a cheaper Fⁱ(R)≡Fʲ(t) with i=j+1 by rank. While j>0 the two preceding states are saturated, since i−1≥1 and t is saturated. [Costed cancellation](../formal/FrontierResearch/SoleProof.lean#L106) keeps the strict bound. At j=0 this leaves a cheaper proof of F(R)≡t, the original equality in reverse. The loop alone did not justify rejection. This special body is also decided by [C087](../research/claims/C087.md).

Thus a decision for all the image tests would decide a family of single-letter word problems. An undecidable image predicate for one fixed G would suffice for a one-letter witness. The [general question](../research/questions/Q005.md) still includes letters outside this family.
