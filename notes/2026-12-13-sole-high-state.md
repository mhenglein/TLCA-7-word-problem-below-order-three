# A stored state can exceed the rank reached by an advance

13 December 2026 · [A183](../research/approaches/A183.md) · ordinary proof · [reading](../reviews/high-state.md)

**Theorem.** Fix P x y = (x x) B(x,y) with

    B = y G₁ … Gℓ,       ℓ≥1,
    G ::= (x x) V | G y | G G,

where each V is any nonempty application tree of y leaves. Then full untyped βη equality of arbitrary closed P-trees is uniformly decidable. The V's may differ and have **unrestricted left depth**. In particular B=y ((x x) ((y y) y)) is included.

The [previous comparison](2026-12-13-sole-square-call.md) bounded all stored call arguments by the largest rank needed for a positive advance. We separate those two bounds. A high stored argument is possible, but at this rank a successful comparison can avoid all advances.

## The last argument distinguishes two kinds of high states

Use the definitions of rank r, edge height h, S(a)=P a, R=P P, D(a)=a a, F(t)=B(P,t), bare, partial and saturated from [A181](2026-12-13-sole-square-call.md#the-clock). Put b=h(B), M the maximum of b+1 and both input heights, L=M+b and H=L+b(L+b). A state is high if its rank exceeds L.

At an initial call R u require

* r(u)≤L+b and h(u)≤L+b r(u),
* h(u)≤M if u is partial,
* if u is high then u=l v with l saturated and r(v)>b.

These conditions will hold at every stored call. Consider its actual states Fⁱ(u), even those not in the search. For non-bare s, F(s) is saturated and its rank increases by ℓ. F(P) has height b and positive rank. Therefore every partial state has height at most M, being either initial or F(P).

Suppose F(s) is high. The preceding s must be saturated, since otherwise h(s)≤M gives h(F(s))≤L. The operator of F(s) is saturated. Its last argument Gℓ(P,s) has rank at most b. Indeed each base R V(s) has rank two, equal to the literal left depth of (x x) V. Each joining application adds one to both rank and left depth, independently of its right child. So the last rank is the fixed left depth of Gℓ.

A high initial state and a high positively advanced state of the same rank cannot be equal. By the [saturated split](../formal/FrontierResearch/SoleProof.lean#L89) their last arguments would be equal, although their ranks lie on opposite sides of b.

## The restricted call comparison

Given a direct proof comparing two calls, the first split gives a strictly cheaper proof on some two states at the same rank. While this rank exceeds L and both times are positive, both preceding states are saturated by the preceding argument. [Costed cancellation](../formal/FrontierResearch/SoleProof.lean#L106) removes one common advance at no higher cost. This terminates since both times decrease. If the rank is still high, a single positive time is impossible by the last-argument test. Both times must then be zero.

Consequently it suffices to try the original two states at matching rank, plus every pair of iterates at a common rank at most L. In the latter test both indices are at most L since ranks strictly increase. These comparisons are sound by congruence and finite call steps. The argument needs only one cheaper proof for completeness and makes no assertion that all matched times have the same cost.

## Closure of the finite set

Keep all words of height at most H. Require the initial-call conditions above at **every** call inside the word. At any other literal site (P a) u require h(a),h(u)≤L, h(u)≤M for partial u, and h(a)≤M unless both a and u are saturated. The inputs qualify. The conditions pass to subtrees. The [non-call check](2026-12-13-sole-square-call.md#non-call-requests) applies unchanged. It uses only the height of a literal V subtree, never a bound on its left depth by ℓ. Here a≠P, so D(a) V(u) has saturated operator and is never a call R V(u). New calls can only be sites in D(a), in V(u), or on the outer spine at a bare or partial u. The preceding checks bound every such new state by height L, so none is high. The non-call children have height at most L+b≤H.

For positive advances needed in the call comparison, every rank along the way is at most L. As before, height grows by at most b while rank grows by at least one. Thus h(s)≤L+b r(s) and h(s)≤M for partial s throughout. These estimates apply to the whole word. In particular every requested F(s) has h(F(s))≤L+b r(F(s))≤L+bL≤H. Each new R V(s), including its application node, is a subtree of that word, so no unit of height is missing from the bound on the domain. We check one step from s to F(s). At bare s the whole result has height b. Otherwise every G(P,s) is saturated. Every newly formed site outside the bases is covered by the [earlier partial and saturated cases](2026-12-13-sole-square-call.md#call-requests). Explicitly, for saturated s the outer spine and the interior of V(s) add no site. For partial s, a new site outside the bases or inside V has operator s and its last argument has height at most M+b. A partial last argument there is s itself. Such a site meets the non-call bounds, or the call bounds with a non-high argument.

It remains to check a new base R V(s) for non-bare s. If V has left depth δ then

    r(V(s)) = r(s)+δ ≤ L+b.

For δ=0 the argument is s itself. Otherwise h(V(s))≤h(s)+b≤L+b r(V(s)), and V(s) is saturated. If V(s) is high, r(s)>L−δ≥M, so s is saturated. Since V(s) is high whereas s is not, δ>0. Write V=J K. The operator J(s) is saturated and the last rank r(K(s)) is at least r(s)>M>b. This is exactly the required property of a high stored state. Inherited sites keep their bounds.

Thus every required request belongs to the finite set. Apply the same least finite closure and [minimum certificate argument](2026-12-13-sole-square-call.md#finite-comparison) with the modified call comparison above. For partials the search still requests only their stored arguments. A proof on the doubles of these arguments can certify this same request, even if those doubles exceed the bounds. A standalone partial may store a large argument. Only doubles actually requested by firing a non-call need the non-call closure check. The non-call rule is unchanged. The restricted call comparison still supplies a strictly cheaper direct proof. This proves both directions.

## The earlier failure and a boundary

Take ℓ=1, V=(y y) y and s of rank L−1 and height L−1 as in [the earlier example](2026-12-13-sole-square-call.md#limit). The newly inserted state (s s) s has rank L+1. Its operator is saturated, and its last rank L−1 is greater than b. It is now an allowed high state.

If V can also use x, the last rank test can fail. For B=y ((x x) ((y y) x)) one gets V(P,s)=(s s) P at rank r(s)+2 with last rank zero. Our proof does not permit such an argument. Even the failure of that inequality alone need not prevent a different separation test. The new proof is ordinary and does not settle general one-letter equality.
