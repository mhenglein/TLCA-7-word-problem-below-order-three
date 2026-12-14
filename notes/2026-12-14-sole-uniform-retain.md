# A fixed-letter reduction to finitely many ground rules

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-retain-route.md) · ordinary reduction

Fix P x y=x (y x V₂ … V_d), d≥2, with
arbitrary V. For **each** such P there is
an algorithm reducing any comparison on
the letter to exactly the same comparison
with finitely many ground equations K.
There are still infinitely many unary
equations. This is a reduction, not a
decision theorem at the remaining ties.

This extends the **ground step** of the
[proof in issue 439](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5d1998d83a21c3ca8eff4bd714b25e87add670a6/notes/2026-12-14-sole-boundary.md)
to the [two-square products](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself).
The newer products allow arbitrary
arguments after the first x. They need
a bound on Q as well as K. At U one must
recover a parameter after d projections,
even though a projection from a single
small representative can leave the set.
We do not assume a positive cut or any
unary separation.

## 1. The finite tests

Use the full equations from §1 of the
two-square argument. Include its separate
D=K(1,0) rule when d=2. A leaf at d=2
can instead use the already uniform
[C119](../research/claims/C119.md) or
[C122](../research/claims/C122.md).
For clarity take h≥1 the maximum of one
and the heights of the V. The formulas
at d=2 also make sense at either leaf.
For the exceptional opening, V₂(n₀,n₀)
is then n₀ and A*(n₀,n₀) is prefixed,
so use the separate uniform algorithms
in these two cases. All uses of the
two-square products below exclude those
two leaves at d=2.

Put w=h+2 and take b≥4w. Let S_b comprise
all finite values with

    K(p,q) only at p,q≤b,       Q_t only at t≤b.

Do not restrict U,Z,S, nonstack prefixes
or literal stack symbols. Mark the 2w
constants

    F_i=K(i,0)     for b−w<i≤b,
    E_j=K(1,j)     for b−w<j≤b.

Every unmarked rigid term in S_b is a J
or opens to a J with children in S_b.

* U,Z and Q₀ use a zero stack against a
  nonstack and the mixed calculations
  with fixed low indices. S uses only
  two nonstacks. At Q_t with 0<t≤b the
  mixed calculation on the right adds
  only diagonal K through t, with Q
  indices at most t. Arbitrary stack
  literals in a parameter are only copied.
  Allowing Q_t for unrestricted t in
  this small set would lose this estimate.
* At p>1,q>0 the coordinate and Q bound
  in a K opening is max(p−1,q,h). At
  the other roots outside the special D
  use max(p−1,q)+h+1. The inequalities
  are from §§1–2 of the two-square
  argument, including small off-diagonal
  exceptions from the last layer. At
  the special D use 2h+2.

For every marked constant ask whether it
is equal in the **full** system to an
explicit J in S_b. For every ordered
pair of marks ask whether they are equal.
These 2w+(2w)² questions are uniformly
semidecidable by enumeration of finite
terms and finite proofs.

As in issue 439 take the largest number
N of positive answers attained at
arbitrarily large b. Fix B≥4w after
which no count exceeds N. Such numbers
exist by the finite range. Given the two
input values, dovetail the searches over
b≥B containing both in S_b. Stop at N
distinct successes for a single b,
immediately at N=0. Then all positive
answers there have witnesses. Choose
c≥b large enough to retain every K rule
in these proofs. Keep all unary rules,
and only K rules through coordinate c.
All larger K are inert. Write ≈ and
≡ for full and retained equivalence.

## 2. Retaining the comparison

A term has a small representative if it
is ≡ to a member of S_b. The following
one-step fact is the transport argument
of [C145](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5d1998d83a21c3ca8eff4bd714b25e87add670a6/research/claims/C145.md)
on rigid values.

If a≈a′ and both have small representatives,
then either a≡a′ or both expose J in the
retained system with each child having a
small representative. Indeed choose such
representatives. Two marked ones use the
saved pair proof. Otherwise one has a J
presentation in S_b. Its marked partner,
if any, has a saved presentation in S_b
too. An actual term with a presentation
cannot be an inert constant. Project in
the retained system to get the required
child representatives.

**Iteration.** On any common prescribed
path of left choices starting with such
a pair, either the endpoints are ≡ or
both endpoints have small representatives.
While the latter property holds, use the
one-step fact with the full equality of
the current pair, obtained by projection.
If retained equality holds at some point,
project it for all the remaining steps.
For this last assertion require the
prescribed steps to exist in the retained
system too. This is automatic on the path
from two instances of the **same** unary
symbol to their respective parameters.
All unary rules remain available. For U
use d choices through the fixed spine and
possibly Q₀ or Z. For the others use one.

We claim a≈a′ with small representatives
implies a≡a′. Induct on the size of a full
common reduct, keeping the representatives
arbitrary. Stacks and a surviving K force
identical literals. At a prefix project the
representatives and use the smaller reduct
under that prefix.

At a J reduct use the one-step fact. If
needed, the actual exposed children reduce
to the respective children of that reduct
by the common-reduct proof. At a name any
parameter steps made before opening can
be made in every copy afterwards. The
openings here are retained. Invoke induction
on both pairs of children and restore the
J and the opening equations.

At a surviving unary root both actual
terms must have that same unary root, and
their parameters have a common reduct
strictly smaller than the given one.
Use iteration along the path just described.
It either gives retained equality of the
parameters directly or gives the required
two representatives for induction on
that smaller reduct. Apply congruence for
the unary symbol. No induction after
opening the surviving unary root is used.

This proves the claim. The converse follows
by inclusion. In particular the comparison
of the two original values is retained.

## 3. Limits

We used only the width of the ground
boundary. The numbers N and B are fixed
for the letter and are not computed by
this argument. Given them the reduction
is effective, including the two directions
of [C121](../research/claims/C121.md) and
the value translation. No normalization
hypothesis occurs. The two d=2 leaf cases
can return a fixed yes or no instance
after their separate decision.

For each retained instance only finitely
many K can appear in forward uses. Bound
all indices of K,Q and stacks by a common
maximum over the inputs, the finite retained
ground openings and 2h+2. The bounds in
§1 give closure, including the inert K
that occur. This does not bound U and Z.
In the earlier fixed-letter result a single
kind of growing unary name remained.
Here two kinds can grow together and each
boundary name admits infinitely many
parameters. Counting all the questions on
these instances would have unbounded width.
Can the possible parameters be reduced to
finitely many tests **independently of the
chosen ground restriction**? This argument
alone does not resolve the [one-letter problem](../research/questions/Q005.md).
