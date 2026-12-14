# The additional position on a right walk

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-wrap-route.md) · ordinary proof, part 1

Use the [two-bound products](2026-12-14-sole-uniform-spaced-products.md)
and the [hidden-slot costs](2026-12-14-sole-uniform-final-y-cost.md)
with

    d≥4,    V₁≠x,    V_d=B y.

Let B have at least three
applications on its left spine
and assume

    ρ = min_{1≤t<d} c(V_t) < ∞,     c(B)≥ρ.

Use h for the actual height of
A=y V₁ … V_d and use H*=3h as
a height bound throughout the
earlier proofs. This includes
all margins and both scales.
The original proofs only use
upper bounds for the height.
We verify the replacements for
the hidden-slot argument.

## 1. Literal recovery

A third application on a spine
has rigid result. Indeed once
an operator is nonstack, the
result is rigid. A stack result
of the first application must
have positive index. Its next
application gives a nonstack.
The same calculation works with
a special positive stack or
special prefix, including zero
adding one to a special input.
Thus B is rigid on all inputs.
The last two products of interest
are literal J's, giving

    A*(a,b)=J(C,J(B*(a,b),b)),    F² A*(a,b)=b,          (1)

where C is the preceding
spine. In particular a layer
retains a given special end.
These literal J's also give
proper common subreducts for
the end. Neither is a designated
square. The product inductions,
literal specialization, compilation
at U, [exact comparison](../research/claims/C121.md)
and the bounds on indices in a
single opening need no change.
The lengths of left paths on
the spine are unchanged.

For consecutive rights in the
[ground](2026-12-14-sole-uniform-rightmost-ground.md)
and [unary](2026-12-14-sole-uniform-rightmost-unary.md)
bounds take two choices per layer,
including at U and W. An
intermediate J in (1) is within
the same opening bounds, even
on a symbolic expression. All
returns to old subterms are as
before. In the ground pass a
stack reached by rights alone
from T_i still has index through
i. From symbolic expressions
at ordinary bound b this gives
the same alternative through b
or at least N. The rule for a
zero operator still adds one
in products. The right walks
from the names in these bounds
recover the actual ends of lists,
without evaluating a slot by a
new zero addition. At Q_j read
j by three rights. At K(i,j)
read j by 2i rights, at Z_p
read zero by 1+2p. All intervening
results are rigid.

## 2. Stack tests

In [ground cost §1](2026-12-14-sole-uniform-final-y-cost.md#1-a-property-of-paths)
the layer implication preserving
C(b,I) now has a new m=0 case.
The first F reaches J(B*,v).
At b=0 only another F is
possible, recovering v. At b>0,
v is a nonstack with the stronger
empty bound at b−1. For a
stack first input, c(B)≥ρ>b−1
gives the empty bound at b−1
on B* by the slot rule. For a
nonstack first input use the
two-nonstack rule at b−1 with
I. These uses need only the
previous path length. Thus L
after F is safe too. All
other m are unchanged, including
the possible first-product delay.
This proves the old cost claims
by the same simultaneous induction.
In particular more than q layers
still suffice for paths of
length q.

Inside a slot in a positive
block i take 2i rights on a
positive stack operator after
stripping the result, and
1+2p on a nonstack operator
of count p. In the latter case
p≤1. This includes square
openings. All K(i,i) used
there are active. The selected
path has length through
q(i)=H*(i+2) after entry.
The new final slot has cost
at least ρ+1 or infinity.
Thus it introduces no new
minimum observation, and the
last-position argument of
[ground alignment](2026-12-14-sole-uniform-final-y-ground.md)
applies at this q. There is
no change in the number of
consecutive walks used there.

## 3. Prefix tests

For the [prefix proof](2026-12-14-sole-uniform-final-y-prefix.md)
the same replacement at m=0
uses c(B)≥ρ>b−1 on a rigid
second input at b>0. At b=0
the two F steps give the old
actual end, even for a positive
prefix. Thus the layer and slot
induction holds. The test P_i
uses 1+2i rights at a literal
x operator and one right at all
others. All intermediates
are rigid. The inside length
again fits q(i). Each increase
is within a single consecutive
walk. The absolute and proper-
subterm bounds still apply.

There is one important extra
case in §2 there. At a position
within the right delay inserted
by an x operator the right
child, if rigid, must reach s
or z by a bounded left walk.
At the new intermediate J its
right child is the actual
next input, as before. At a
layer its right child is now
J(B*,b). Follow stripped
operators in the tree B y for
at most h steps to reach s
or the stripped b. Indeed
all inputs are nonstacks.
On reaching the latter there
are at most i remaining layers,
costing at most di choices,
then at most h more through the
original operand subtree. This
gives di+2h≤di+H*. It also
covers a final prefixed operand
by stripping at the left path.
At an original subtree the old
di+h bound still applies.

Consequently [both opposing
tests](2026-12-14-sole-uniform-final-y-opposed.md)
use the same inequalities with
H*. The position beyond dk+H*
is still available. At a
position before entering the
slot the right child is an
ordinary slot, including B y,
on two nonstacks. In particular
the proper-subterm contradictions
there are unchanged.
