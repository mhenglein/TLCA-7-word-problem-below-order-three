# Bound a growing stored argument by the other word

13 December 2026 · [A195](../research/approaches/A195.md) · ordinary proof candidate for review

**Claim.** Let A be any nonempty application tree of y leaves. Set C(Z)=(x x) Z and

    P x y = (x x) B(x,y),        B = y C((y C(A)) y).

There is a uniform decision procedure for full untyped βη conversion of arbitrary finite closed P-trees. The case A=y fails the second test of the [nested-call theorem](../output/pdf/subterm.pdf#page=4). This proof keeps the first test and replaces the non-call comparison at a bare last argument.

## What grows

Use R=P P, S(a)=P a, D(a)=a a, and the [rank, height and cost conventions](2026-12-13-sole-square-call.md#the-clock). All words here are closed trees over this P. Bare means P, partial means P a, saturated means that the operator is an application. Write

    K(a)=D(a) A(P),    E(a)=S(a) P,    J(a)=D(a) E(K(a)),    Q(a)=S(J(a)).

For a non-bare a, direct substitution gives

    B(a,P)=Q(a),         E(a) → D(a) Q(a).
    r(K(a))=r(J(a))=r(E(a))=r(a)+2,          r(Q(a))=r(a)+3.

Thus firing E(a) can expose E(K(a)) and the same pattern repeats. The key is to compare Q(a) with the other word v without putting Q(a) into the ordinary set. Each continuation to Q(K(a)) will have a proper subtree of v as opponent.

## The special comparison

Use the [first split](../formal/FrontierResearch/SoleProof.lean#L89), [partial comparison](../formal/FrontierResearch/SoleProof.lean#L212) and [paired split](../formal/FrontierResearch/SoleCancel.lean#L44). A certificate for a pair is a direct proof or a proof on its doubles. Either implies equality by [diagonal cancellation](../formal/FrontierResearch/SoleCancel.lean#L87). Head paths can be restored for free in the cost. When one member of a distinct pair of equal rank greater than one is saturated, the paired split of its doubles yields a strictly cheaper direct proof, since the alternative requires two partials.

**Step 1.** For non-bare a, write p=r(a)≥1. Equality Q(a)≡v requires v=S(t), by class. A direct proof gives a cheaper certificate comparing J(a) to t. If the certificate uses doubles, use the paired split to get a direct proof since J(a) is saturated and has rank p+2. This argument also applies when the words are identical, as the paired split itself needs only ranks above one. Now t is saturated of the same rank.

We claim t must be h w with **saturated** h. If instead t=S(z) u, rank forces r(z)=p. The operator D(a) of J(a) is saturated, while S(z) is partial, so the latter must fire before the first split. This forces

    E(K(a)) ≡ B(z,u).

The left rank is p+4. For u=P the right rank is p+3. For non-bare u equality requires r(u)=p+3. In that case B(z,u) is an application with operator u and final argument

    G = D(z) ((u (D(z) A(u))) u),       r(G)=p+2.

At its first split the right side can have final rank only p+2 or p+3. Indeed a saturated operator u can move only internally. A partial u=S(c) has r(c)=p+2 and can fire once to leave saturated D(c) and final argument B(c,G) of rank p+3. The left side E(K(a)) has final rank zero or r(Q(K(a)))=p+5, since K(a) is saturated. The two sets of ranks are disjoint. No such equality is possible.

Consequently after checking v=S(h w) with saturated h, compare

    D(a) ≡ h,         E(K(a)) ≡ w.

Both have strictly cheaper direct proofs by splitting J(a) and h w. Conversely these comparisons suffice by congruence.

**Step 2.** Put c=K(a). Equality E(c)≡w requires w saturated and of equal rank. Write w=l u.

* If l=S(z), then z is non-bare of rank r(c). At the first split either neither side has fired or both have fired, since otherwise the two operators would be partial and saturated. With neither fired the comparison forces u=P by rank. With both fired the last comparison is Q(c)≡B(z,u). This too forces u=P, since Q(c) is partial and B(z,u) is saturated for non-bare u. Require literal u=P and compare c,z. In the unexpanded case the left proof on S(c),S(z) gives a cheaper certificate on c,z. In the expanded case the comparison on D(c),D(z) is already such a certificate. Restore any later operator steps. The converse follows by congruence.
* If l is saturated, the left must fire. Require D(c)≡l and Q(c)≡u. Restoring operator steps gives cheaper direct proofs of both. The converse uses the single root step.

No other case is possible. In the second case repeat Step 1 with c,u. This is structural recursion on the opposite word since u lies strictly inside v. At each ordinary request reject unequal ranks before asking for a finite-domain pair. Thus every direct proof on the special comparison supplies certificates for all its ordinary requests at strictly smaller cost.

## Returning to a finite set

Let b=h(B), M=max(b+1, both input heights), L=M+b, N=L+b and H=L+bN. Use the [site domain for nested calls](2026-12-13-sole-subterm.md#a-finite-comparison), additionally requiring rank at most N on **every subtree**. Both inputs qualify. On a positive call step from s to F(s) of rank at most L, new subtrees have rank at most r(s)+b≤N by induction on the literal expression. Inherited ones keep their bounds. Call closure and the high-state cutoff there need only test 1, automatic since ℓ=1. The proof for non-call expansions with non-bare last argument also uses no marks and gives new children of height at most L+b=N. All their subtree ranks are at most N.

At a non-call expansion with last argument P we have a non-bare and h(a)≤M. Request D(a) as usual. Its only possible new site is small. For the last comparison use these cases.

1. Both sides expanded and both ended in P. The comparison of D(a),D(z) alone suffices, by diagonal cancellation and congruence on the original words. It has a cheaper proof from the operator premise.
2. Both expanded and exactly one ended in P. Reject this choice by the partial and saturated mismatch on their new final arguments.
3. Only this side expanded. Use the special comparison against the other last argument, a subtree of the opposing ordinary word. Its direct proof is cheaper by the first split. If needed reverse the proof at the same cost.

The resulting ordinary requests only require subtrees of the opponent and terms Kⁱ(a) or D(Kⁱ(a)). Put aᵢ=Kⁱ(a). We have

    r(aᵢ)=r(a)+2i,        h(aᵢ)≤M+2i.

Indeed h(A(P))≤b and doubling then applying increases the height by at most two above the larger of M and the preceding height. Each aᵢ for i>0 is saturated. Doubling it and applying the result to A(P) introduce no sites except those in the small fixed A(P). At i=0 the possible site in D(a) has data of height at most M. Thus all inherited and new sites satisfy the original bounds. Once rank agrees with the opponent, the requested term has rank at most N. Its earlier prefixes and their doubles along the construction have no larger rank, and inherited pieces and A(P) are small. Its height is at most M+N≤H. This proves the extra bound and membership of all needed requests.

Finally use the [least closure on pairs](2026-12-13-sole-square-call.md#finite-comparison) with these substitutions for the non-call rule. The special comparison performs finite work against the literal opponent independently of the truth of smaller requests. The only queries it returns are ordinary pairs in the finite set. Correctness in both directions follows from the special comparison, the unchanged call cutoff and the same induction on certificate cost. This gives a decision for the stated family.

The proof uses that at a bare input the new last child is exactly S(D(a) E(K(a))). Changing the final y inside (y C(A)) y to a non-leaf tree can leave a partial last child in the new site. The disjoint final-rank argument above then needs rechecking. No decision for arbitrary letters follows.
