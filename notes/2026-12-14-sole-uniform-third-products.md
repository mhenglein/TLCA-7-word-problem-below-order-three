# Which right choices fail?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-third-route.md) · ordinary proof, part 1

Take A=y V₁ V₂ y. Use the
[first-return decision](2026-12-14-sole-uniform-exits.md)
whenever it applies, including
V₁=x. Thus we may assume a
positive tie in at least one
pass. In particular A contains
x y and (y^j x) y for some j≥2.
Powers in arguments are right
nested. Use exactly the
[products of the two-bound
proof](2026-12-14-sole-uniform-spaced-products.md).
Their termination and realization
require rigidity through the
third application. We check this
along with the projections.

## 1. The exception at zero

For all layer inputs a,b except
the case described below

    F(A*(a,b)) = b                                        (1)

literally, with F the actual
right child of the J opening.
Indeed with b a nonstack the
first product is rigid. With
b a positive stack the first
product has one prefix and
the second is rigid. In both
cases the final y is attached
directly. Include a special
high input of the extra unary
system among nonstacks, with
the evident raw first product
when it acts.

Take b=n₀. The first product
is the value of V₁ prefixed
once. If that value is a
nonstack, the second product
is rigid and (1) still holds.
If it is n_t, the second
product is σU with

    U=H_{t+1}(V₂*(a,n₀)).

Thus the third gives Q(U),
where Q denotes the active
Q₀=Z₁. In particular the
result is still rigid. This
also verifies the required
shape for the ground products,
U edits, mixed products and
the special system, interpreting
high indices by the same
symbolic clauses.

A nonleaf evaluated expression
can be a stack only when it
is a zero application to a
stack. The only expression
giving n₀ is a leaf assigned
n₀. Hence V₁ can have the
exceptional stack value at
a≠n₀ only in these cases.

* V₁=y^s y, s≥0. Here t=s.
* V₁=y^s x, s≥1 and a a
  positive stack n_p. Here
  t=p+s.

At a=n₀ any right comb is
possible. Q has the equation

    Q(u) → J(u,A*(u,n₀)).

Unless V₁=y^s y, the second
input n₀ is therefore seen by
F **twice** from the exceptional
layer. The second use of (1)
has a rigid first argument u.
The equation itself can give
a J exposure without looking
at u.

## 2. An infinite right walk

For the rest of this section
take V₁=y^s y. In this case
V₂ contains both x y and y x.
Indeed V₁ uses only y and the
bottom of the outer spine
cannot supply either required
mixed pair. Define on rigid u

    f(u) = H_{s+1}(V₂*(u,n₀)).

The operand of H is a nonstack
since it contains a rigid input.
Thus f is a fixed finite template
on an opaque rigid argument.
The actual equation becomes

    Q(u) → J(u,Q(f(u))).                                    (2)

In particular no number of F
choices here gives n₀. The same
form occurs with a special
argument inside the unary system.
In the ordinary ground syntax f
uses only measured indices through
2h+4 outside its argument by the
mixed product bounds. Indeed
products on u,n₀ use stacks only
from pure zero combs through h.
The H action uses at most s
additional stack levels, each
with a nonstack second input.
For the unary comparison enlarge
the original level bound g₀ of
[the hidden-slot argument](2026-12-14-sole-uniform-final-y-prefix.md#3-the-cost-of-testing-a-parameter)
to include every ordinary level
in f on an opaque rigid input.
In neither pass does **iteration**
of f increase the maximum beyond
the larger of this fixed bound
and the original bound.

## 3. Consecutive rights

A stack seen by consecutive
rights from an ordinary T_i
term in the ground pass still
has index through i. At a
symbolic image with ordinary
bound B such an index is still
through B or at least N.
Indeed use the [original right
walk calculation](2026-12-14-sole-uniform-rightmost-ground.md#1-a-right-walk).
An exceptional final layer can
now take one extra choice to
give zero, or give no stack
at all. At Q itself the same
reasoning applies. At a pure
comb of y's use (2). At every
intermediate point in that
iteration the measured bound
uses just the one opening and
the fixed bound in §2. The
same checks work at special
indices, including an inactive
G where the path stops.

In particular the cost h+1
per right walk on bounds at
least 2h+4 in [ground alignment](2026-12-14-sole-uniform-final-y-ground.md#1-before-the-first-event)
is unchanged. With V₁=y^s x
the second choice from Q
uses a rigid first input, so
any further low indices there
are through h. A special or
high index in the argument
of Q is carried opaquely.

For unary levels the [consecutive
right walk estimates](2026-12-14-sole-uniform-rightmost-unary.md#2-counting-walks)
likewise hold. The bounds for
one opening through a Z or K
still apply. With (2) the
additional iterations introduce
only low levels in f on the
argument of Q. High counts on
specified bases or proper subterms
remain on those same arguments.
No further iteration is needed
in the other cases. Thus the
same bounds work for arbitrary
left walks interspersed with
the prescribed number of right
walks, including on a symbolic
path until raw. One can take
g₀ larger to cover all low
ground and Q templates as in
the original proof.
