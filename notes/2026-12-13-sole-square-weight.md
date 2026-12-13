# A discount on squares of higher rank

13 December 2026 · [A161](../research/approaches/A161.md) · [ordinary proof, independently reviewed](../reviews/edge-square.md)

**Claim.** Let m≥1, B(x,y)=y (x^m (y y)) and P x y=(x x) B(x,y). Write x^0 t=t and x^(i+1) t=x (x^i t). One algorithm decides unrestricted untyped βη conversion of arbitrary closed P-trees, uniformly in m.

Use the [working paper](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/8d72dee027f63fe9ae06598f6183f5c338a370af/paper/sole.tex), Sections 2–4. Write S(a)=P a, D(a)=a a, R=P P and F(w)=B(P,w). The equality criterion is on the translations. Its head-step proofs allow the following simple rank test.

## A necessary test

Suppose a saturated word l v has rank p>2 and v is non-bare of rank q. Before the first split its final rank is either q or q+1. Indeed the operator has rank p−1>1. A saturated operator only steps internally. A partial operator S(a) with a non-bare can contract at the root once, replacing v by B(a,v), of rank q+1. Its new operator D(a) is saturated. Therefore two such words with disjoint two-element rank sets cannot be equal. This test does not require deciding whether a root actually steps.

A square means a **literal** tree D(b), detected by syntactic identity of its children. A square of rank d>2 has a non-bare final argument of rank d−1.

## Algorithm

As in [the first weight argument](2026-12-13-sole-weight.md), accept identical trees and reject rank or class mismatches of the two **whole words**. Both calls R u and R v are saturated of rank two. Compare the classes of their states only after aligning the ranks, even if the original states u and v are in different classes. Split partials by injectivity. Split saturated words with two saturated operators. Above rank two, if both operators are partial, take the unexpanded split. To see necessity, step on both sides. The new operators are saturated. Thus the updates are equal. An update at P is partial and one at a non-bare state is saturated. In the first case the old endings were both P, in the second they have equal rank since each update added one. Apply cancellation at equal final rank to the original pair. Sufficiency is congruence.

For calls R u, R v, compare at the earliest common state rank. The update on P gives S^(m+2)(P), a partial of rank m+2. On any non-bare w it gives the saturated word w S^m(D(w)) of rank r(w)+1. Thus there is always a common state rank. Equal initial ranks need no advance. For two unequal positive ranks advance just the smaller one. Against P, advance P to the other rank if that rank is at least m+2. Otherwise advance both to m+2 and reject since a partial cannot equal a saturated word. These decisions use the [matched-time equivalence](../formal/FrontierResearch/SoleCancel.lean#L287).

If just one side advances and its result is saturated of rank d, require a saturated unchanged state of that rank. **Reject if the unchanged state is a square and d≥4.** Indeed the advanced word is F(w) with r(w)=d−1. Its last argument S^m(D(w)) has rank d+m, since each P prefix adds one. Thus the two-element test separates it from a square with last argument of rank d−1. In all surviving cases compare the aligned states. As elsewhere reject class or rank mismatches before recursion.

The remaining case above rank two is P a u against h v with h saturated, in either order. Step on the left and split. Compare D(a) with h and B(a,u) with v. Write k for the original rank and d for the common rank of B(a,u),v after testing classes and ranks. If u is non-bare, **reject when v is a square and d≥k+2**. Indeed r(a)=k−2≥1, so the final argument a^m D(u) of B(a,u) has rank k−1. Its outermost operator a is non-bare. The rank therefore depends only on a, independently of m. Its possible final ranks are k−1 and k. The square has possible final ranks d−1 and d. They are disjoint. All rejection tests are necessary conditions for equality.

## Descent

Let N=32(m+1), W(i)=N^i. For a saturated parent of rank p with final argument t of rank q set the coefficient c(p,t) by the following rules, in order.

1. If t is not saturated, use zero.
2. If t is a square and q≥p+2, use zero.
3. If t is a square and q=p+1, use six.
4. Otherwise use twelve.

Charge the parent W(p)+c(p,t) W(q). Charge each partial one. The weight H is zero on P, and the root charge plus the greater child weight on applications. The sum on a compared pair strictly decreases under direct splits and passing to stored arguments.

**Calls.** An advance ending at a partial costs m+2, paid by W(2) on the source call. A step from a non-bare state to rank j increases weight by at most 2W(j)+12W(j−1)+m. Indeed D(w) adds at most W(j)+12W(j−1), its m prefixes cost m, and the root of F(w) has a partial ending. Including the possible first step from P, all increases to rank d total less than 4W(d). To see this, each summand is at most 3W(j) since N≥64 and m<N/32. The geometric sum is at most 3W(d) N/(N−1), and m+2≤N. Here d≥2. The unchanged state is saturated. The square test ensures its call of rank two pays a surcharge of at least 6W(d). Thus the total drops.

**One forced step.** The charge on D(a) is at most W(k−1)+12W(k−2)<W(k), so the left comparison decreases. In the right comparison count only new charges, since at most one copy of a or u occurs on each path. If u=P then B(a,P)=S(a^m R). The added weight is at most 2+13m W(k−1)<W(k). This includes R and the outer partial.

Suppose u is non-bare, so d=r(u)+1 and v is saturated. Put e=c(k−1,D(u)). Each of the m inner nodes in a^m D(u) has rank k−1. The innermost one is charged W(k−1)+e W(d). The others cost at most 13W(k−1) each. The root of B costs at most W(d)+12W(k−1), and D(u) costs at most W(d)+12W(d−1). Thus the total increase over max(H(a),H(u)) is at most

    (2+e) W(d) + 12W(d−1) + 13m W(k−1).

The old parents pay at least 2W(k)+c(k,v) W(d). If d<k, the displayed increase is less than 2W(k) since e≤12 and N=32(m+1). If d=k, then e=6 and c(k,v)=12. If d>k, then e=0 and c(k,v)≥6 by the second square test. In both remaining cases 12W(d−1)≤W(d) and 13m W(k−1)<W(k), so again the old charges exceed the increase. This proves strict descent.

The comparisons are therefore total, and the local equivalences prove correctness by induction. Only literal squares receive the discount. The argument gives no claim for arbitrary updates or for an equality test in which one can silently replace a tree by an equivalent one before measuring it.
