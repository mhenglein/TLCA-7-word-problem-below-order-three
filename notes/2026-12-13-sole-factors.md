# Recovering a left factor from a word and a rank

13 December 2026 · [A212](../research/approaches/A212.md) · ordinary proof · [independent reading](../reviews/sole-factors.md)

Fix a letter P x y=(x x) B(x,y). The leftmost leaf of B is y at depth d≥1. There is no restriction on the right subtrees of this spine. All words are finite application trees over P alone. Write ≡ for full untyped βη conversion. Define

    S(a)=P a,     D(a)=a a,     R=P P,     F(w)=B(P,w).

**Theorem.** Given a closed word t and a natural number m, we can compute a candidate L(t,m) such that

    f v ≡ t   and   r(v)=m    imply    f ≡ L(t,m).

For t an application the candidate is strictly shorter in tree height than t. Even without m, two candidates suffice for all possible f. This is a covering property. A candidate need not actually occur.

In particular, for B=y G and any saturated s there is just **one equality test** for the existence of a predecessor. Compute a specific w of smaller height and test s≡F(w). This replaces the quantifier in [Initial](../formal/FrontierResearch/SoleOrigin.lean#L11). It does not yet give an algorithm for the remaining equality.

## What is visible at a product

Take height zero at P and one plus the maximum child height at an application. Take rank r(P)=0, r(f v)=1+r(f) when f≠P and r(P v)=1+r(v). Rank is at most height. Call P bare, S(a)=P a partial, and k u with k≠P saturated. A **saturated operator** h is itself of the form k u with k≠P. This implies r(h)≥2. Neither positive rank nor rank at least two suffices for saturation. For example R=P P and P R are partial of ranks one and two. These three syntactic classes are disjoint under conversion. Rank is invariant. For any two products whose operators are saturated, equality is equivalent to equality of the respective operators and arguments. The [first-split proof](2026-12-13-sole-cancel.md#first-splits) uses the full conversion calculus. We use no inference from a weak normal form.

Whenever r(v)>0, r(B(a,v))=r(v)+d by following the left spine. For v=P the body is an application, so in all cases

    r(B(a,v)) > r(v).

See [growth](../formal/FrontierResearch/SoleCancel.lean#L10). The rank of any body on two inputs depends only on their ranks by [structural induction](../formal/FrontierResearch/SoleCancel.lean#L124).

For saturated t=k u of rank n+1≥3 construct a pair (h,b) as follows.

* When k is saturated, take (k,u).
* When k=S(a), take (D(a),B(a,u)). Here r(a)=n−1≥1, so D(a) is saturated.

In either case t≡h b, h is saturated of rank n, and h has the height of k, strictly below that of t. In the second case the equality follows by one step. For this rank at least three, the pair is unique up to conversion among presentations with a saturated operator, by the product splitting fact. No such assertion applies to a call R u, whose operator is partial. Only h and the rank of b have to be computed.

## The algorithm and its proof

For a bare input return P as a default. No product is equivalent to it. On a partial t return P, since f v must itself be partial. On a saturated t of rank two return R, since its possible operators have rank one and R is the only such word.

In the remaining case use the pair (h,b) above and put

    L(t,m) = h                       if r(b)=m,
             S(L(h,n−1))             otherwise.

Recursion strictly decreases height. The second result has height at most that of h by induction, since h is an application. Thus every result on an application has smaller height. The base cases include t=R, of height one, and t=R u, of height at least two.

Suppose f v≡t with r(v)=m. In the recursive case f has rank n≥2. If f is saturated, splitting gives f≡h and v≡b, selecting the first branch. If f=S(c), then c is non-bare of rank n−1. The step

    f v → D(c) B(c,v)

has saturated operator D(c). Splitting gives D(c)≡h and B(c,v)≡b. Thus r(b)>m, selecting the second branch. Apply induction to c c≡h with last rank n−1. This gives c≡L(h,n−1), as needed by congruence. The argument permits both input products to have fired. We need no equality test in the algorithm.

For any fixed t the only dependence on m is the first comparison with r(b). The recursive argument n−1 depends only on t. Thus the possible outputs number at most two. Both can be needed. For B=y x we have

    (P R) R  ≡  (R R) (R R).

The two operators have rank two, but the first is partial and the second is saturated. The respective last ranks are one and two. An equivalent input of the same last rank would have given the same operator class by the theorem.

## Predecessors at arbitrary depth

Write B=y V₁ … V_d with left association. Fix any closed a. For a target t look first for a non-bare w with t≡B(a,w). The required rank of w is q=r(t)−d. Reject this case if r(t)≤d. Otherwise compute each mᵢ=r(Vᵢ(a,w)) from r(a) and q by the rank recursion alone. Start at t and apply L successively with m_d, m_{d−1}, …, m₁. If an input to L is bare the case is impossible. Call the final output z.

Indeed, when a witness exists, after each step we have a representative of the corresponding shorter application prefix of B(a,w). The inductive assertion uses congruence and the theorem, with the original suffix ranks mᵢ. In particular z≡w, and its height is at most the height of t minus d. This yields the equivalence

    (∃ non-bare w, t≡B(a,w))   iff   z≠P and t≡B(a,z)

when the computation has not already rejected. The reverse direction takes z itself. For the bare case there is only the test t≡B(a,P). Both cases can hold for d>1 by the [collision](../research/claims/C091.md).

For B=y G, a=P and saturated s the bare case is impossible since F(P) is partial. Here q=r(s)−1 is positive, m is the rank of G at ranks 0 and q, and z=L(s,m) is non-bare by construction. Therefore

    Initial(s)    iff    s ≢ F(L(s,m)).

This equivalence includes the rank-two call case. Passing to least representative heights also gives a general constraint. If μ(t) is the least height of a word equivalent to t, then μ(f v)≥μ(f)+1, by using a shortest representative of f v in the theorem. Hence μ(B(a,w))≥μ(w)+d even for w=P. This is an inequality between integers, with no algorithm for μ assumed.

## The remaining test is real

For G=(x x) y put k=P P P P P and h=D(k). Then h is saturated of rank five. Compare

    s₊ = h (R h),       s₋ = h (R k).

Both have the same whole rank, the same saturated operator and final rank two. Both yield z=h. The positive case is F(h) itself. In the negative case s₋≡F(h) would force R k≡R h by splitting. The [negative control](../formal/FrontierResearch/SoleOrigin.lean#L164) excludes this. Thus even a candidate of the right rank and class can fail. It is the equality test that distinguishes these cases.

There is no analogous finite cover of **right** factors, even modulo conversion. The one word R P is equivalent to R Fⁱ(P) for all i by root steps. Strict rank growth makes the right factors pairwise inequivalent. Likewise, even though z is shorter than s, F(z) need not be. In the positive example F(z) is s₊ itself. A termination argument for testing the equation, or a different reduction for a single fixed letter, remains necessary for [Q005](../research/questions/Q005.md).
