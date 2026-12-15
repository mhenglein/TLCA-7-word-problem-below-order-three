# A right choice before the collision

15 December 2026 · [theorem and notation](2026-12-15-sole-intact.md#2-the-position-of-a-hit) · ordinary proof

Suppose the first opposing mark on the walk occurs at position
t<l=d−t of the last layer. At position l we are **earlier**
on that walk, since the slots are visited in decreasing order.
Put X=P_l(a,v). The observations are

    F X = v,    F² X ∼ b,    L^{l−t} X ∼ M.

Here b is a stack of index j on ground or a prefix of count j
on the parameter s of M=U_j(s) in the unary pass. The opposing
presentation Y at X is still small and unmarked. Its right
child therefore has a small representative modulo ≡.

At a fixed ceiling the walk through X and then to the right is
literal on the list side. In particular v is rigid and the
slot is y. A common reduct at X is a J with a proper common
subreduct on v and the exposed right child of Y. The
[usual induction](2026-12-15-sole-intact.md#1-what-has-to-be-transported)
at v now gives the required shifted small representative.
The original surviving-name clauses at the list root still
apply before this argument. In particular a surviving U₀ on
ground allows starting from its parameter at layer one.

## Rank at the right child

In the rank arguments the left choices to X are nonempty.
Use the [ground](2026-12-14-sole-uniform-spaced-ground.md#1-proofs-and-questions)
or [unary](2026-12-14-sole-uniform-spaced-unary-transfer.md#2-ranked-proofs)
rules. At identical classes the right children agree already
at H. At a J comparison their proof is a premise. Either
suffices. The only remaining possibility for distinct classes
is a common ordinary context f, of left length q≤d, with
parameters u and u′. Both classes expose at H, so this is
not a free-name step. We show that either F gives the
parameters themselves or this context proof is impossible.

* At Q, S or Z, F enters at least one layer. Its own F is
  rigid by the two-right formula, impossible. This covers
  also the overlap Q₀=Z₁.
* For a whole U_m or a residual, the position is P_q on
  n₀,σ^m u. At q=d its second right child is σ^m u.
  Thus ground is impossible, and the unary case forces m=j.
  At q=1 with m>0 the first product again has a nonempty
  right delay. Otherwise F gives V_q evaluated on these
  inputs, since even the first product has rigid result.
  A literal x fails rigidity. A literal y requires m=0
  and F then gives the parameter on **both** sides.
* For a nonleaf slot giving a rigid value, the operator
  must be a nonstack. A positive count gives a rigid delay
  at the next F. At count zero that next F gives the
  operand of the slot. Stack indices there are at most h
  by zero additions on n₀. A count j so large can only be
  on u, by zero additions to σ^m u. Indeed a positive stack
  operator creates count one, a nonstack operator gives
  count zero, and a zero operator adds one. There are at
  most h additions. These facts hold also at designated
  squares and in compiled first products.

Thus on ground the only possibility is the direct parameter
case. In the remaining unary case F² X ≈ σ^j u, forcing
u ≈ s. But L^q X gives u, and

    q ≤ d ≤ l−t+d−1.

At distance l−t+d−1 from X we have the first product of
the marked U_j, an action of level j on s. From u we can
therefore continue left to this action, then use its
[high-count path](2026-12-14-sole-uniform-wrap-paths.md#3-prefix-tests)
at level j−2 to observe σ^{j−2}s. This is a jump from u to
s after collapse, contradicting the [strict size decrease](2026-12-14-sole-uniform-final-y-prefix.md#3-the-cost-of-testing-a-parameter).
The initial left walk adds no right choices. This handles
even residuals with q>l. The contradiction uses full
openings only for a necessary condition.

In the direct parameter case the parameter premise has
strictly smaller rank. It compares v with the right child of
Y modulo the old classes. We may now apply the one-image
assertion at smaller rank and rebuild. No general assertion
of rank decrease for a right choice in a context proof is
used.

## The five-slot example

With V₁=V₄=y and B=y V₁ V₂ V₃ let v be the value of B y on
n₀,b. The mark opens to J(v,v). After n−1 preceding layers
the first product of the final layer is exactly this mark.
The [old collision](SoleUniformWrap.lean) is at distance
5(n−1)+4 from the start. At distance 5(n−1)+1 take F at
slot four. It gives v directly. The walk to that slot has
passed no possible mark of the obstructing type, by the
position bound. For the same collision inside an ordinary
U₀ use [literal expansion](2026-12-15-sole-intact.md#3-an-ordinary-u-at-low-level).
