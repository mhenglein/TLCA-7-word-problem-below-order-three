# Bound the rank of a call argument before bounding its height

13 December 2026 · [A181](../research/approaches/A181.md) · ordinary proof · [reading](../reviews/high-cutoff.md)

**Theorem.** Fix ℓ≥1 and a single letter P x y=(x x) B(x,y). The following class has a uniform decision procedure for full untyped βη equality of arbitrary finite closed P-trees.

    B = y G₁ … Gℓ
    G ::= (x x) V | G y | G G

Here V is any nonempty application tree of y leaves whose left depth is at most ℓ. The left depth counts edges from the root to the leftmost leaf. The choices of V and G are independent at different occurrences. Applications associate to the left.

For example let B=y ((x x) (y y)), R=P P and D(s)=s s. Then

    R s → R (s (R D(s))).

The inserted call R D(s) is on a different state. Keeping R s at this position is not justified by the [original-state replacement](2026-12-13-sole-frozen.md). The key is that D(s) has rank r(s)+1. For non-bare s this is exactly the rank of the new state s (R D(s)). The argument below needs no change of representative.

## The clock

Write S(a)=P a and F(t)=B(P,t). A word is bare P, partial S(a) or saturated (its operator is an application). Use the [four rules](../research/claims/C019.md) and their cost, the maximum number of splits and fresh tests on a branch. Let h be edge height and define

    r(P)=0,       r(s t)=1+(if r(s)=0 then r(t) else r(s)).

We use the [first split and rank theorems](../formal/FrontierResearch/SoleProof.lean). Equality preserves rank and the three classes. Rank never exceeds height. A call R u is precisely a saturated word of rank two. For non-bare w, F(w) is saturated of rank r(w)+ℓ. The state F(P) has positive rank and height b=h(B). Thus the successive ranks strictly increase, even on the first step.

Set M to the maximum of b+1 and the two input heights. Put L=M+b and H=L+bL.

**Rank cutoff.** Suppose two calls R u, R v have state ranks at most L. Assume each partial initial state has height at most M. Then a direct proof between the calls yields a strictly cheaper proof on Fⁱ(u), Fʲ(v) at some common rank at most L.

To prove this, split the saturated calls after any head steps before the first split. Their operators stay R and their states advance, giving a cheaper proof at a common state rank d. If d>L, both have advanced at least once. Neither preceding state can be bare, since F(P) has height b. Neither preceding state can be partial. The only partial states in a sequence are an initial partial of height at most M, or possibly F(P) of height b. One more step from such a state has height at most M+b=L. Both preceding states are therefore saturated. The [costed cancellation lemma](../formal/FrontierResearch/SoleProof.lean#L106) strips the common F without increasing the proof cost. Indeed all operators along its left spine are saturated, so successive splits recover the two preceding states. Repeat until d≤L. No common step has been removed across a partial input.

This gives a finite comparison on calls. Try only pairs of states of matching rank at most L, with both indices at most L by strict increase. The converse uses the corresponding finite call steps and congruence. The rule neither requires a predetermined match nor bounds all head reductions.

## The finite set

Call a literal occurrence S(a) u a site. Impose the following conditions on all sites of a word.

1. For a call (a=P) require r(u)≤L and h(u)≤L+b r(u).
2. At any other site require h(a),h(u)≤L. Also require h(a)≤M unless **both** a,u are saturated.
3. In all cases a partial last argument u must have h(u)≤M.

Take the words of height at most H satisfying these tests. Both inputs belong to this finite set and taking subtrees preserves membership. We check only returned requests. A reduction performed inside an arbitrary larger word need not preserve the bounds.

### Non-call requests

At a non-call site S(a) u the new children are D(a) and B(a,u). Their heights are at most L+b≤H. Subtrees inserted as arguments already satisfy all site conditions. We check new sites alone.

If a and u are both saturated there is no new site. Every new operator is saturated. Otherwise h(a)≤M. In D(a) a new site requires a=P c, in which case the two data c,a have heights at most M. If c=P the new site is a call R a, whose state has rank and height at most M. The same check applies to each D(a) inside B.

Every base of G becomes D(a) V(u). Its operator D(a) is saturated since a is non-bare. Every G therefore has saturated value, and combining G's or applying one to u creates no further site at the join. Inside V(u), if u=P all new subtrees have height at most b. For saturated u no new site arises. For partial u=P c every substituted fork is saturated. A new site has operator u, stored input c of height below M, and last argument of height at most M+b=L. A partial last argument can only be the leaf value u, of height at most M.

It remains to inspect the outer spine u G₁ … Gℓ after substitution.

* For saturated u there is no new site.
* For partial u=P c only u G₁ is a new site. Both inputs used to form G₁ have height at most M, so G₁ is saturated of height at most L. The data c,G₁ satisfy all bounds, including the call case c=P.
* For u=P only P G₁ G₂ can be a new site, and only when ℓ≥2. Its two data are saturated G values of height at most L. This is precisely why the stored input may exceed M when both data are saturated.

### Call requests

For i with r(Fⁱ(u))≤L consider the standalone state s=Fⁱ(u). We show that it satisfies the site conditions and

    h(s) ≤ L+b r(s),        h(s) ≤ M if partial.

At i=0 use the call conditions. For a step to t=F(s) of rank at most L, height grows by at most b and rank grows by at least one. This proves the first inequality, hence h(t)≤H. Only a bare s can give a partial t, and h(F(P))=b. A bare input also gives all site bounds directly since every subtree then has height at most b.

Now suppose s non-bare. In t each G starts with a call R V(s). Joining G's and applying one to s creates no additional site at the join. Inside V(s) the same argument as in the non-call case applies. A partial s has height at most M. A saturated s introduces no new site inside V(s), regardless of its height.

Let δ be the left depth of V. For non-bare s,

    r(V(s))=r(s)+δ ≤ r(s)+ℓ=r(t) ≤ L.

If δ=0 then V(s)=s, so its height already meets the call bound. If δ≥1,

    h(V(s)) ≤ h(s)+b ≤ L+b(r(s)+1) ≤ L+b r(V(s)).

A partial V(s) must be s itself. Thus all newly inserted calls meet both bounds. On the outer spine a new site can only be s G₁ for partial s=P c. Again the stored input c is small and G₁ is saturated of height at most M+b. This completes the induction.

## Finite comparison

On the finite square of the set just described, start with identical pairs. Discard rank and class mismatches. For S(a), S(c) request **only the pair a,c**. For calls use the rank cutoff. For all other saturated pairs compare corresponding children after independently choosing zero or one available root step per side. Close under these clauses until no pair is added. Every successful clause is sound by congruence or finite root steps.

For completeness, certify a pair s,t at cost n by either a direct proof on s,t or a proof on D(s),D(t) of that cost. This disjunction concerns proofs. The pair D(s),D(t) need not be a vertex in the search. In particular a standalone partial S(a) may have D(a) outside the finite set. The induction for a,c accepts either certificate for a,c, and only requires that a,c themselves are in the set. Both are subtrees. See the same distinction in [Cert](../formal/FrontierResearch/SoleSiteGraph.lean#L17) and [certified](../formal/FrontierResearch/SoleSiteGraph.lean#L115).

Give each true pair the least such cost. Certificates on doubles imply equality by [diagonal cancellation](../formal/FrontierResearch/SoleCancel.lean#L87). A direct proof on distinct partials gives a cheaper direct or double proof on the stored arguments by [partial comparison](../formal/FrontierResearch/SoleProof.lean#L212). For direct proofs on calls use the rank cutoff. For every other saturated pair, expanding a non-call leaves saturated operator D(a), so later head steps stay in that operator. Restoring them in the first split gives cheaper proofs on the required children. For a proof on the doubles of distinct words, ranks of the words agree and exceed one. The [paired split](../formal/FrontierResearch/SoleCancel.lean#L44) gives either a cheaper direct proof on the pair or a cheaper double proof on the stored arguments of two partials. In the first case use the direct argument just given. In every case the chosen clause has children of strictly smaller minimum cost. Induction proves completeness. This is a mathematical proof using the cited earlier results. The cutoff and new finite set are outside Lean.

## Limit

For ℓ=1 with V=(y y) y and B=y ((x x) V), the inserted state on non-bare s has rank r(s)+2 while the new state has rank r(s)+1. The rank comparison in the call proof fails. This is an actual failure of closure. With M=b+1 choose s saturated of rank L−1 and height L−1 by applying R successively to L−2 copies of P. The word R s satisfies the site conditions, and F(s) has rank L. Yet R V(s) inside it has state rank L+1. This falsifies the proposed invariant outside the theorem. It does not decide equality for that body.
