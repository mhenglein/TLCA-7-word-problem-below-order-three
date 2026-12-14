# The periodic case with only y in V

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [common definitions](2026-12-14-sole-uniform-double-basic.md) · [products](2026-12-14-sole-uniform-double-y.md) · ordinary proof

Here α=w=y and every chain operator
is y. Write G(v)=A(a,v), independent
of a, with G^k denoting iteration.
Keep the auxiliary comparison of
[the y case, §2](2026-12-14-sole-uniform-double-y.md#2-ground-equations).
We need (2) on ordinary arguments,
where the proposed trim no longer
has a marked right child.

## 1. Counting right choices

For a rigid value take successive
right children of exposed J, with
no stripping. Write δ for the
number of choices to the first
positive ordinary prefix, or infinity
if none. This number is invariant
by exposed child comparison. We
will not need a decision of infinity.

Let C_k=V(σ^k r), starting at
J(S_k(r),σ^k r) and applying m
copies of Y_k^r. Thus

    G(σ^k r) = J(r,G^k(C_k)).

At k=0 each y in the chain and
the final y applies J(r,−). One
more right step goes through
the core. Hence

    δ(G(r)) = N+δ(r).

For k>0 the core takes one step
to the prefix k. Each Y_k^r on
a rigid t gives J(r,G^k(t)),
costing 1+kN steps to t. Thus

    δ(C_k) = m(1+kN)+1,
    δ(G(σ^k r)) = N(1+(m+1)k).

In particular that positive prefix
on the path has count k itself.

## 2. Unique predecessor

At a rigid s test whether s≈G(σ^k r).
An exposed J is necessary. Its left
child supplies r. A positive k can
be at most the greatest prefix count
in s or in any of its finitely many
reachable rule templates, allowing
zero as the default bound. Indeed
exposure and projections along that
finite right path would reach the
prefix k. Active unary parameters
have rigid sort, so substitution
never adds prefix counts together.
Try all these candidates and zero
using the auxiliary comparison.
The test is invariant even though
this bound can depend on syntax.

The δ formula distinguishes all
positive candidates. Suppose zero
and h>0 both work. Then

    δ(r)=hN(m+1),      C₀≈G^h(C_h).

For m≥1 take one left choice to
obtain r≈G^{h−1}(C_h). Its right
side has δ congruent to −1 modulo
N, a contradiction. At m=0,h≥2
take two left choices, obtaining
r≈G^{h−2}(C_h) and the same
contradiction. Here N=2. At m=0,
h=1 the first comparison gives
J(r,r)≈C₁, impossible because the
right children have different counts.

## 3. Termination

Use W_i(s)=L_i(s) if the predecessor
test fails. On success use

    W_i(s) = B_{i+1,k}(r)     k>0,
           = W_{i+1}(r)       k=0.

A continuing step takes the exposed
left child. If δ(s) is finite it
decreases by N. In any infinite run
left choices would reach a ground
rule, since S projects to its
own argument. E exposes L and
stops. The remaining ground names
are K_j,D_j with j>0.

Here I_j=G^j. The left path from
K_j reaches D_j. To see this,
G on an ordinary operand projects
to its stripped operand. On n_j
the core of V is D_j and all
subsequent operations are n_j on
ordinary inputs, giving σ G^j.
After stripping, each such step
is undone by j left choices. Thus
from K₁=G(V(n₁)) and from
K_j=G^j(n_j) at j>1 the path
goes through the stripped V(n_j)
and reaches D_j.

At D_j the right child is G^{p_j}(n_j).
For j>1 this is G(n_j), positively
prefixed. At j=1 it is G²(n₁),
equivalent to G(σ K₁) since
G(n₁)=σ G(V(n₁))≈σ K₁. In
both cases δ(D_j) is finite.
An infinite run is therefore
impossible.

This gives a computable invariant
operation on classes. As in the
[common test](2026-12-14-sole-uniform-double-basic.md#5-how-to-apply-a-stream)
it realizes stream application on
representatives by induction on
the remaining run. Put ω_i · r=W_i(r)
and ω_i · σ^k r=B_{i,k}(r) at k>0.
The predecessor is detected whenever
the input is G(σ^k r), proving (2).
At two streams the E argument is
unchanged, since G of a stream uses
a core with nonrigid right child and
then free labels. This supplies the
test used in [the remaining products](2026-12-14-sole-uniform-double-y.md#4-products-with-streams-and-the-zero-stack).
