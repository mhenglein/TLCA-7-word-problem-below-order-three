# Only a bare last argument needs the smaller bound

13 December 2026 · [A198](../research/approaches/A198.md) · ordinary proof · [reading](../reviews/bare-mark.md)

**Theorem.** In the [nested-call decision](../output/pdf/subterm.pdf#page=1) keep the grammar and test 1. Replace the entire second test by the following condition.

> In every literal subtree (y p) y of B, the expression p contains only y leaves.

Full untyped βη conversion of all closed words over the fixed letter P remains uniformly decidable. For example B=y C((y C(y)) (y y)) now qualifies. At the bare substitution the right input of the inner site is P P, a partial, and the stored input contains the marked symbol. Thus this example fails the earlier test. Here and below C(V)=(x x) V.

## The bound

Use V ::= y | V V | V G and G ::= C(V) | G V | G G. Fix B=y G₁ … Gℓ with ℓ≥1. For every C(V) require V=y or δ(V)≥ℓ where δ is left depth. Let P x y=(x x) B(x,y), R=P P, D(a)=a a, F(s)=B(P,s) and V[s]=V(P,s). Use the [earlier rank r and height h](2026-12-13-sole-square-call.md#the-clock). Bare means P, partial means P z, and saturated means an application with an application as operator.

Let b=h(B) in the expanded expression, M the maximum of b+1 and both input heights, and set

    T=M+b,       L=T+b,        H=L+b(L+b).

Use all words of height at most H with the following conditions on every site (P a) u.

1. At a call, a=P, require r(u)≤L+b and h(u)≤L+b r(u). If r(u)>L require u=V[s] literally for some C(V) in B with δ(V)>ℓ, s saturated and r(s)>T.
2. At any other site require h(a)≤T and h(u)≤L. Only if u=P impose the stronger h(a)≤M.
3. At all sites require h(u)≤T if u is partial.

The inputs qualify. The conditions are inherited by subtrees and decidable by finite checks. In particular any s in the test of item 1 is a subtree of u. The new stored-input cap T also applies when both data are saturated. We check closure only for the children requested at a split, after the selected root steps on the words being compared. No closure under reductions in an arbitrary surrounding context is needed. In particular, reducing inside the last argument of a larger site can take its height beyond T.

## Children of a non-call

At a non-call site a≠P. The new children are D(a) and B(a,u), both of height at most L+b≤H. All old sites inside a,u are inherited. In each copy of D(a), a new site requires a=P z. Its stored input z has height below T, and its last argument a is partial of height at most T. If z=P the call has a state of height at most T. These statements hold for every last input u.

If u=P then h(a)≤M. The whole word B(a,P) has height at most T. A call inside it is small and every new site meets all bounds except possibly the smaller cap when the last input is P. Collapse each literal (x x) at C to the single value d=D(a). After substitution d is saturated. In this tree of d and y, only y becomes bare and a new partial must have the form (y p). A site with bare last argument must therefore arise at (y p) y. By hypothesis p has no d, so h(p(P))≤b≤M. Sites inside d were already checked.

Suppose u is non-bare. Think of the same tree with leaves D(a),u. Every new application of such values is saturated, since all leaf values and all intermediate values are applications. The only possible new site outside D(a),u therefore has operator u=P z, in which case h(u)≤T. Its stored input z has height below T. Its last argument is never bare. A partial last argument can only be the leaf value u and then satisfies the T bound. Every last argument in this case has height at most T+b=L, since h(a),h(u)≤T and the expanded expression has height b. If z=P the new call state has height at most L and is not high. For saturated u there is no such site. Thus L bounds the last argument exactly where needed, even when h(u)>T in the saturated case.

## Children of a call

At calls use the two alternatives of [Lemma 3](../output/pdf/subterm.pdf#page=3). Compare the two original states at matching rank or any two iterates of equal rank at most L, even if their starting ranks differ. Along both orbits ranks strictly increase. Every partial state has height at most T, since it is initial or F(P). Thus a positive advance above L has a saturated predecessor. As before, the first split gives a strictly cheaper proof of a state comparison. Cancel common high advances. If only one positive time remains at high rank then

    B[t] ≡ V[s],         r(t)=r(s)+δ(V)−ℓ>r(s)>T.

Both inputs are saturated. The [Lean separation theorem](../formal/FrontierResearch/SoleSubterm.lean#L244) excludes this. We may therefore stop at two initial times or at rank at most L. The new syntax condition plays no role in this argument.

In a requested positive step s to F(s) we have r(F(s))≤L. Height grows by at most b, so h(s)≤L+b r(s) propagates and the whole F(s) has height at most L+bL≤H. At s=P the whole height is b and all tests hold. Otherwise each full C(V) becomes the saturated R V[s] with partial operator R. Every other new join has saturated value, and a new site there must have partial s itself as operator. The same argument as above gives stored input of height below T and a non-bare last argument of height at most L, or at most T if partial.

For a new call R V[s] the state has rank r(s)+δ(V)≤L+b. The state is s itself or a saturated word of height at most h(s)+b≤L+b r(V[s]). In the high case

    r(s)+ℓ ≤ L < r(s)+δ(V),

so δ(V)>ℓ and r(s)>L−δ(V)≥T. Hence s is saturated as required. This covers every newly inserted call at every nesting depth.

## Decision and boundary

Use the [finite closure](2026-12-13-sole-square-call.md#finite-comparison) with the call rule just proved. At distinct partials ask only for the stored pair. At other saturated pairs outside calls compare the two children after zero or one available root step on each side. Congruence and the selected finite steps give soundness. The unchanged certificate argument accepts a direct proof or a proof on doubles for the same pair. The first split, cancellation at high rank and non-call closure supply a choice with strictly cheaper certificates. Thus induction on minimum certificate cost gives completeness, also for divergent inputs. No new Lean comparison is asserted.

The earlier counterexample B=y C((y C(y)) y) still breaks this invariant. Take a saturated left comb a of height M. The expansion of (P a) P contains (P (D(a) P)) P. Since h(D(a) P)=M+2, the smaller cap on a bare ending fails. This is a limit of this choice of finite set, not an inequality of the words.
