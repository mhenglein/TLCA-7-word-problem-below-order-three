# Follow the two calls when their ranks coincide

13 December 2026 · [A186](../research/approaches/A186.md) · ordinary proof · [reading](../reviews/subterm-loop.md)

**Theorem.** Take any nonempty application tree A of y leaves. Define a single letter P by

    P x y = (x x) B(x,y),      B(x,y)=y ((x x) V(x,y)),
    V(x,y)=A(y) ((x x) y).

There is a uniform decision procedure for full untyped βη conversion of every pair of finite closed trees over this P.

For A=y y put R=P P. The new argument of an inserted call and a positive advance respectively have the forms

    T(s) = (s s) (R s),          F(t) = t (R T(t)).

Their last arguments both have rank two. The separation by [different last ranks](2026-12-13-sole-high-state.md) does not apply. Instead, if the two displayed terms were equal at high rank, their last calls would have to be equal. The same comparison would arise again with a cheaper finite proof.

## Separation by descent

We first allow **any** A(x,y) with leftmost leaf y. All words compared here and in the consequence below are closed trees over this one P. Thus each satisfies the [alphabet predicate](../formal/FrontierResearch/SoleRank.lean#L10) for B, which is preserved by substitution and iteration. Let m be its left depth, including m=0 for the leaf. Put δ=m+1 and

    T(s)=A(P,s) (R s),          F(s)=s (R T(s)).

The whole B has left depth one to y, so it satisfies FromY B 1. The depth δ of V is at most its height, and V is a subtree of B. Hence δ≤h(B).

Use [the earlier definitions](2026-12-13-sole-square-call.md#the-clock). Write r for rank and ≡ for full conversion. A saturated word is an application whose operator is itself an application. For saturated s, A(P,s), T(s) and F(s) are saturated, with ranks r(s)+m, r(s)+δ and r(s)+1 respectively.

**Lemma.** If a and c are saturated closed P-trees and r(a)≤r(c), then R a and R T(c) are unequal.

Suppose otherwise. Choose a direct proof of minimum cost among all such counterexamples. The [first split on calls](../formal/FrontierResearch/SoleProof.lean#L134) gives a strictly cheaper proof of

    Fⁱ(a) ≡ Fʲ(T(c)).

Since both initial states are saturated, each step increments rank by one and preserves saturation. Rank invariance gives i−j = d = r(c)+δ−r(a) ≥ 1. Along the FromY B 1 path, remove j common final steps by [costed cancellation](../formal/FrontierResearch/SoleProof.lean#L106). This gives a proof, still strictly cheaper than the one chosen, of

    F(t) ≡ T(c),           t=F^(d−1)(a).

The two operators t and A(P,c) are saturated. [Splitting](../formal/FrontierResearch/SoleProof.lean#L89) the last arguments now gives R T(t) ≡ R c at still smaller cost. [Reverse the proof](../formal/FrontierResearch/SoleProof.lean#L36) at the same cost. Both c,t are saturated and r(t)=r(c)+δ−1≥r(c). Thus c,t are a counterexample of the original kind, contradicting minimality. This includes δ=1, when the rank inequality need not improve.

**Consequence.** For saturated closed P-trees t,s the words F(t), T(s) are unequal. If their ranks agree then r(t)=r(s)+δ−1≥r(s). Their last arguments would contradict the lemma.

## Finite comparison

Return to a pure tree A(y). Write S(a)=P a and D(a)=a a. Keep the [finite comparison for high states](2026-12-13-sole-high-state.md#the-restricted-call-comparison). Let h be edge height and set

    b=h(B),   M=max(b+1, both input heights),   L=M+b,   H=L+b(L+b).

Use all words of height at most H with the following requirements on every literal site S(a) u.

* If a=P, require r(u)≤L+b, h(u)≤L+b r(u). If r(u)>L, also require u=T(s) for some saturated s.
* Otherwise require h(a),h(u)≤L, with h(a)≤M unless both a and u are saturated.
* In every case require h(u)≤M when u is partial, meaning u=P z.

The test for T(s) is literal. Read s from the final R s and check the expression. The domain is finite, hereditary and contains the inputs.

As before, for two calls try their initial states at equal rank, and any pair of iterates with equal rank at most L. At a common rank above L after a positive time, the predecessor is saturated. A bare or partial predecessor has height at most M and the next state would have height at most L. Remove common final steps while both times are positive and the rank is high. If exactly one time is still positive at high rank, we would have F(t) ≡ T(s) for saturated t,s. The consequence above excludes this. This proves completeness of the stated cutoff with a strictly cheaper proof on the requested states. Its soundness follows from finite call steps and congruence.

### Non-call children

At S(a) u with a≠P the new children are D(a) and

    B(a,u) = u (D(a) (A(u) (D(a) u))).

Their heights are at most L+b. All occurrences inside a,u are inherited. When both a,u are saturated every new operator is saturated. Otherwise h(a)≤M. The possible site in D(a) has data z,a if a=P z, both small. This includes z=P. At either application of D(a) there is no site since D(a) is saturated.

For saturated u the tree A(u) creates no site and its value is saturated. For partial u, h(u)≤M. All forks in A(u) are saturated, and a new site inside it has operator u, with stored input smaller than M and final argument of height at most L. A partial final argument there must be u. The join A(u) (D(a) u) can be a new site only if A is a leaf. Its final argument is saturated. If u=P, the tree A(P) has height at most b, and at this join any partial operator has stored input of height at most b. In each case needing the join check, D(a) u is saturated of height at most L. At the outer application a site requires partial u and again its final argument is saturated of height at most L. Thus each new call has rank at most L in its state, and the other bounds hold.

### Call children

Consider a step from s to F(s) in a requested positive iteration with all ranks at most L. Inductively h(s)≤L+b r(s) and h(s)≤M if partial. Height increases by at most b and rank by at least one, so F(s) fits the overall height bound. Only s=P can produce a partial, and then all new subterms have height at most b.

For non-bare s the inner R s obeys the call bounds already. If s is saturated the only new sites are the two calls. If s is partial every other join is covered by the same checks on A(s), the join with R s and the outer application as above, now with a=P. All new subtrees in that case have height at most M+b, with every partial last argument equal to s or inherited. At the remaining call R T(s) we have

    r(T(s))=r(s)+δ≤L+b,       h(T(s))≤h(s)+b≤L+b r(T(s)).

Here δ≥1 and T(s) is saturated. If its rank exceeds L then r(s)>L−δ≥M, so s is saturated. This is precisely the required high-state condition.

Finally, close identical pairs under the comparison rules on this finite domain. The partial rule requests only the stored pair. The induction on the least cost allows either a direct proof of the pair or a proof on its doubles, whether or not the doubles lie in the domain. Non-call expansion has the children just checked. Thus the [finite comparison argument](2026-12-13-sole-square-call.md#finite-comparison) applies unchanged apart from the call rule proved above. This proves both directions.

The separation lemma allows a mixed A, but the domain check used a pure A. For example A=y ((x x) ((y y) y)) inserts a further call R ((s s) s) whose argument need not have the form T(w) at high rank. The proof makes no decision claim for arbitrary mixed A or arbitrary letters.
