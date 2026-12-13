# Compare a context with a proper subterm

13 December 2026 · [A188](../research/approaches/A188.md) · ordinary proof · [reading](../reviews/subterm-ordinary.md)

A comparison of two calls can force an update on just one side. It may seem that this loses all information about where to compare next. When the expression on one side occurs inside the other, the update can restore that relation. A strictly cheaper proof then pays for restarting the argument.

## Statement

Write C(V) for the literal tree (x x) V. Use the following two sorts of expressions.

    V ::= y | V V | V G
    G ::= C(V) | G V | G G
    B = y G₁ … Gℓ,      ℓ≥1.

Thus B has sort V. A **subterm** is the expression at the end of a path of zero or more child edges. A proper subterm uses at least one edge. The children of an application are its two operands. C(V) has only the child V, so the internal (x x) is excluded. The leaf y has no children. For a V expression write δ(V) for its left depth down to y. Let b=h(B) be the usual edge height **after** expanding every C. In particular δ(V)≤h(V)≤b for every V in B. Use two finite tests.

1. At every C(V), either V=y or δ(V)≥ℓ. For ℓ=1 this test is automatic.
2. In B replace each (x x) at a C by a symbol d. Color d saturated. Color y bare, each application with bare left child partial, and every other application saturated. At every literal (y p) q require the following. If p contains d then p and q must both be saturated. If q contains d then q must be saturated.

**Theorem.** For P x y=(x x) B(x,y) passing these tests, full untyped βη equality of arbitrary finite closed trees over P is uniformly decidable.

For example set U₀=y, Uₙ₊₁=(y y) C(Uₙ) and B=y C(Uₙ). The first test is automatic. At each (y y) C(Uᵢ) the first input is y and the second is saturated. This gives every nesting depth. The [earlier last-call example](2026-12-13-sole-last-loop.md) is n=1.

## The subterm lemma

Here we need only test 1. Use [rank r, the three classes and the cost of a proof](2026-12-13-sole-square-call.md#the-clock). Put R=P P. For any subterm X write X[t]=X(P,t), in particular C(V)[t]=R V[t]. Let F(t)=B[t]. Throughout the argument s and t are closed trees over the one specified letter P. Substitution and iteration preserve that alphabet. Take any saturated t with r(t)>b.

* Each V[t] is saturated of rank r(t)+δ(V). Every application in its left spine has a saturated operator.
* Each G[t] is saturated of rank at most b. A base C(V)[t] has rank two. Every application in the G grammar increases the left rank by one, so the rank equals the expanded left depth. In particular a non-base G has rank greater than two and saturated operator.

**Lemma.** If X is any subterm of B, including B itself, and Y a proper subterm of X, then X[t] and Y[s] are unequal for all saturated closed P-trees t,s with r(t)≥r(s)>b.

**Proof.** Choose a counterexample with the least direct proof cost, varying both subterms and both words. Equality preserves rank. Different sorts cannot match. If Y=y, then X must be a non-leaf of sort V, whose rank is strictly greater than r(s). If either side is a C, both must be, by rank two.

In the remaining application case write X=X₁ X₂ and Y=Y₁ Y₂. Fix one occurrence of Y in X. It lies in Xᵢ for some i. Both operators are saturated. The [split on children](../formal/FrontierResearch/SoleProof.lean#L89) gives a cheaper proof on Xᵢ[t], Yᵢ[s]. Now Yᵢ is a proper subterm of Xᵢ, even if Xᵢ is Y itself. This contradicts minimality.

In the call case write X=C(A), Y=C(Q). Then A contains C(Q), so A is a non-leaf of sort V. The occurrence C(A) itself lies in B, hence test 1 gives δ(A)≥ℓ. The [split on calls](../formal/FrontierResearch/SoleProof.lean#L134) gives a strictly cheaper proof comparing

    Fⁱ(A[t])  and  Fʲ(Q[s]).

Both initial words and all iterates are saturated. [Cancel](../formal/FrontierResearch/SoleProof.lean#L106) common final steps at no additional cost until at least one time is zero. Each step increases rank by ℓ.

* If both times are now zero, the cheaper proof compares A[t] to Q[s]. The latter context is a proper subterm of A.
* If the first time is zero and the second is positive, the proof compares A[t] with F(z)=B[z], where z is the preceding iterate on the second side. Here r(z)=r(t)+δ(A)−ℓ≥r(t). [Turn the proof around](../formal/FrontierResearch/SoleProof.lean#L36). The pair B,A contradicts minimality.
* If only the second time is zero, then r(Q[s])>r(A[t]). Thus δ(Q)>δ(A) since r(t)≥r(s). In the cheaper comparison B[z] with Q[s] we have r(z)=r(s)+δ(Q)−ℓ≥r(s). Use the pair B,Q.

In both restarts z is saturated and the new right context is a proper subterm of B. This proves the lemma.

## A finite comparison

Use the [comparison for stored states](2026-12-13-sole-high-state.md#the-restricted-call-comparison) with

    M=max(b+1, both input heights),   L=M+b,   H=L+b(L+b).

Use only words of height at most H. At every site (P a) u impose the following conditions.

* At a=P require r(u)≤L+b and h(u)≤L+b r(u). When r(u)>L require u=V[s] literally, for some C(V) in B with δ(V)>ℓ and some saturated s with r(s)>M.
* At a≠P require h(a),h(u)≤L and require h(a)≤M unless both data a,u are saturated.
* In either case require h(u)≤M for partial u.

The extra test is finite since s must be a subtree of u. The domain is hereditary and contains the inputs.

On calls use the initial pair of states if ranks agree and every pair of iterates with equal ranks at most L. Try the latter even if the two initial state ranks differ. Their indices are at most L. In any comparison of calls the first split gives a cheaper proof on states of equal rank. Above L every positive iterate has a saturated predecessor. Indeed the only possible partial states are initial partials and F(P), of heights at most M. One step from a partial or bare state has height at most L. Cancel common final steps at high rank. A remaining single positive time would give

    B[t] ≡ V[s],         r(t)=r(s)+δ(V)−ℓ>r(s)>M,

where t,s are saturated. The subterm lemma excludes this. Thus the stated call rule is complete with strictly cheaper proofs. Finite steps and congruence give soundness.

### Why the domain suffices

Check only new sites. Write D(a)=a a. A non-call expansion has children D(a) and B(a,u) of heights at most L+b. If a,u are saturated every new operator is saturated. Otherwise h(a)≤M. A site in D(a) requires partial a and its data have heights at most M, also when it is a call. Every copy of D(a) is saturated.

For saturated u there are no further sites. If u is partial, h(u)≤M. In the expression on y and d from test 2 we substitute u and D(a). Each newly joined application has saturated value. Its operator is partial only at a literal u=P z, with h(z)<M. The last argument has height at most L and if partial must be u. Hence all sites meet their bounds, including calls when z=P.

For bare u=P in this non-call, a≠P and h(a)≤M. The whole B(a,P) has height at most M+b=L. The colors are the actual classes. Apart from sites inside D(a), a new site must come from (y p) q. The substituted p,q have heights at most L and any part without d has height at most b. Test 2 gives precisely the required exceptions. A stored input exceeding M occurs only with two saturated data. A partial last argument is small. If the stored input is P, the new call has state of height at most L. This proves non-call closure.

In a requested step s to F(s) with r(F(s))≤L, height grows by at most b while rank increases by at least one. Thus h(s)≤L+b r(s) propagates and the entire new word has height at most L+bL≤H. At bare s=P, the entire F(P)=B(P,P) has height b, so every new part is small. Here R=D(P) is partial. We do not use test 2 in this case. A partial s has height at most M. For non-bare s, each C(V) gives the saturated word R V[s]. Its internal operator R is partial. We check these calls separately below. All other joins of the grammar have saturated value. A new site at such a join needs a partial s in operator position and is bounded as above. At every new C(V) the argument V[s] has rank r(s)+δ(V)≤L+b. For V=y it is s itself. Otherwise V[s] is saturated with

    h(V[s])≤h(s)+b≤L+b r(V[s]).

If this argument has rank greater than L, then δ(V)>ℓ because r(s)+ℓ≤L. Also r(s)>L−δ(V)≥M, hence s is saturated. This verifies the extra test. The argument includes calls inside other call arguments, with the same original s.

Apply the [finite closure and induction on the least certificate cost](2026-12-13-sole-square-call.md#finite-comparison). The search only needs a,c from two partials P a,P c. Either a direct proof on the children or one on their doubles certifies that same request. The new call rule and the two closure checks above are the only changes. This proves the theorem.

## Two limits

Let A=y C(y) and B=(y C(y)) C(A). Now ℓ=2 and δ(A)=1, violating test 1. For any saturated s of rank above b take t=A[s]. Then r(t)>r(s), but

    C(A)[t] = R A[A[s]] = R F(s) ≡ R s = C(y)[s].

Here C(y) is a proper subterm of C(A). This refutes the unrestricted subterm lemma. It does not refute decidability for this B.

For test 2 take B=y C((y C(y)) y). With u=P and a saturated of height M, for example a left comb of height M, a non-call expansion creates the site (P (D(a) P)) P. The stored input has height M+2 and the other input is bare. The site condition fails. The finite domain proof covers neither this failure nor arbitrary binary letters. The decision theorem is ordinary mathematics. The [subterm lemma](../formal/FrontierResearch/SoleSubterm.lean#L244) and the [first counterexample](../formal/FrontierResearch/SoleSubterm.lean#L297) are now in Lean.
