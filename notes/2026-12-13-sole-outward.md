# A large application may stop creating new sites

13 December 2026 · [A175](../research/approaches/A175.md) · ordinary proof

Let P x y = (x x) B(x,y) where B is an application with leftmost leaf y. Write S(a)=P a, R=P P, D(a)=a a and F(u)=B(P,u). The words are all finite closed trees over P. Equality means unrestricted untyped βη convertibility of their translations.

A word is bare P, partial P a, or saturated (its operator is an application). A **site** is a literal subtree (P a) u. Its data are a,u. Call the site **terminal** if both data are saturated. Otherwise call it **live**. These are descriptions of the literal tree before conversion. Terminal refers only to creation of new sites at a step. A terminal site can contain many old sites and can itself take a step.

**Theorem.** The following finite tests on B suffice for a uniform decision of equality on every pair of words over the given P. They allow B=y ((x y) (y y)).

## Four substitution tests

Compute the class of every node by giving the two variables the indicated classes. A fork is partial if its operator is bare and saturated otherwise. A new site is a fork L V of B where L evaluates to a partial. It has a stored input C given by L=P C after substitution. We inspect only literal forks of B. Nodes internal to a substituted word are inherited.

1. Test each of the three settings (x,y) = (bare, partial), (partial, bare), (saturated, bare). Let p denote the variable assigned bare. At every new site apply the following checks.
   * If L is a leaf, its partial value stores a proper subtree of the substituted word. There is no check on C in this case.
   * Otherwise L must be p T and C is the value of T. If T and V both evaluate to saturated words, skip this site. In all other cases require T to be a single leaf or to contain only p.
   * In either case, if V evaluates to a partial, require V to be a single leaf or to contain only p.
2. Test (x,y) = (bare, saturated). Each new site must have both data saturated, or the entire site L V must contain only x. Here L necessarily has the form x T. The two data are the values of T,V.

These tests quantify over nodes and four assignments, not over words. The unknown stored input of a partial leaf never has to be classified.

**Example.** Put B=y ((x y) (y y)). When x is bare and y partial, the root has operator y and a saturated argument. The inner site (x y) (y y) stores y and has a saturated argument. The site y y has leaf operator and leaf argument. When y is bare, x partial or saturated, only x y can be a new site, with a bare last argument. When x is bare and y saturated, the only new site (x y) (y y) has both data saturated. In particular F(s) for saturated s contains the possibly very large site (P s) (s s). The [previous tests](2026-12-13-sole-wild.md) forbid both x y and (x T) U.

## Bounds

Use edge height h. Set b=h(B), let M be the maximum of b+1 and the two input heights, and let ℓ be the left depth of B. Define

    f(j) = M + b + (M−j)b       for 0 ≤ j ≤ M
    L = f(0),    N = 4L + 2b + ℓ,    H = L + Nb.

Impose the following conditions on every site of a word.

* At a live site (P a) u require h(a)≤M and h(u)≤f(h(a)). If u is partial, also require h(u)≤M.
* At a terminal site require height of the whole site at most H.

A word satisfying the conditions is admissible. We assert closure for the requested subtrees, the returned children of a step at the root, and the standalone states of a call. The claim does not extend to replacing a subtree by its reduct inside an arbitrary enclosing word. Both inputs are admissible. Taking subtrees preserves this property. A body instantiated at words of height at most j has height at most j+b. A body using only the bare variable has height at most b after substitution. These facts follow by induction on trees.

## Non-call expansions

Take an admissible (P a) u with a non-bare. Check the two requests D(a), B(a,u) of a step and split. All inherited sites remain admissible. Only new sites require attention.

If a and u are saturated, no application newly formed in either tree has a partial operator. Indeed every substituted leaf and every new fork is saturated. The two trees can grow to height H+b, but no new site appears. This is the reason for distinguishing terminal sites.

In every other case h(a)≤M and h(u)≤L. Both requests have height at most L+b≤H, so all new terminal sites pass. In D(a) a new site can occur only when a=P c. Its data are c,a and both have height at most M.

* For u=P use one of the two settings with y bare in test 1. Both substituted heights are at most M. At a new live site the stored input has height at most M. It is part of a substituted partial, a substituted leaf or a tree built from P of height at most b. The same height bound holds for a partial last argument. Any other last argument has height at most M+b, which is at most f(j) for every allowed stored height j.
* For partial u both data are non-bare of height at most M. Every substituted fork is saturated. Thus a new partial operator or partial last argument must be a substituted leaf. The stored input and any partial last argument have height at most M, and any other last argument has height at most M+b.
* For saturated u the live case requires a=P c partial. Every new site has operator a. Its stored height h(c) is h(a)−1. A partial last argument can only be the leaf value a, of height at most M. For every last argument v we have

      h(v) ≤ max(h(a),h(u)) + b ≤ f(h(a)) + b = f(h(c)).

Thus the operator decrease pays for one full substitution, even if u is tall. The argument covers arbitrary duplications.

## Calls

Take an admissible R u. This is live with stored input P. We need the states F^i(u) alone, for 0≤i≤N. They have height at most L+ib≤H. We prove by induction that each is admissible and has height at most M whenever partial. The claim at i=0 follows from the call and its subtree.

For the induction step take i<N. At a bare state the entire result has height b. At a partial state use (bare, partial) in test 1. Both substituted heights are at most M. Exactly as in the bare-ending case above, a live site's stored input and partial last argument have height at most M, and all other last arguments have height at most M+b. At a saturated state test 2 sends every new site either to the terminal case, covered by H, or to a tree of height at most b. Inherited sites keep their bounds. Since B starts at y at positive depth, the result on a non-bare state is saturated. This completes the induction. No claim of admissibility of every wrapped iterate R F^i(u) is needed.

## Termination and correctness

The following uses the [four-rule theorem](../research/claims/C019.md), the [clock and first split](../formal/FrontierResearch/SoleProof.lean) and the [certificate argument](2026-12-13-sole-wild.md). Their hypotheses here are a single letter of the displayed form, B starting at y at positive depth and closed requests. The earlier syntax restrictions were used to prove closure, which we have replaced above.

Use the finite set of admissible words of height at most H+b. Accept identical pairs, discard mismatched ranks or classes and try the following clauses.

* Compare partials on their stored arguments.
* Compare calls R u and R v on some F^i(u),F^j(v) with 0≤i,j≤N.
* For other saturated pairs compare corresponding children after zero or one exact root step on each side. Such a step is possible only at a site.

The rank is at most height. A call has rank two and is the only saturated form of that rank. The clock r(u)+r(v)+r(F(u))+r(F(v))+ℓ is at most N. Two equal saturated non-calls can be split after zero or one root step per side since a non-call expansion leaves saturated operator D(a). Any later head steps can be prefixed to the operator comparison. The bounds above cover all indicated children, including the case where a terminal parent has a child larger than H. The child still lies below the overall bound H+b and no new site must be bounded there.

On the finite square take the least relation generated by these clauses. Congruence and finite head reductions prove soundness. For a true pair define the certificate cost

    κ(s,t) = min { n | there is a four-rule proof of s ≡ t or of D(s) ≡ D(t) at cost n }.

Here cost counts splits and fresh tests on a longest charged branch. The minimum runs over both types of proof. The latter implies direct equality by [diagonal cancellation](../formal/FrontierResearch/SoleCancel.lean#L87). A direct proof on distinct partials yields a cheaper certificate on the arguments. On saturated words, the first split and clock give cheaper direct proofs for the children of some permitted choice. For a certificate on doubles of different words the two ranks agree and exceed one. The [paired split](../formal/FrontierResearch/SoleCancel.lean#L44) gives either a cheaper direct proof on the same words or a cheaper proof on the doubles of the stored arguments of two partials. Use the direct case in the former alternative and strip the partials in the latter. Thus some successful clause has strictly smaller κ for every child. Induction on κ proves completeness. Doubles used only as certificates need not be stored.

## Limits

The root qualification matters. The independent reader proposed B=(y ((y (y y)) y)) x, R=P P, t=(P R) R and q=R (P t). The body passes all four tests and has height 5. At M=6 the input q is admissible. A step on t gives D(R) B(R,R) of height 7. Replacing t inside q makes the argument of the outer call partial of height 8, violating M. The algorithm requests children or unwrapped states. It never needs that in-place replacement.

In B=y ((x y) x), substituting x=P and saturated y=s creates (P s) P. Its stored input can be unbounded and the second datum is bare. Test 2 fails. This diagnoses a failed bound. It proves nothing about decidability for that letter. Neither this criterion nor its mathematical proof is part of the previous Lean theorem.
