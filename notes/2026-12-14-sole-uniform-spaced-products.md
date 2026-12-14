# A left observation and a right operand

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-spaced-route.md) · ordinary proof, part 1

Throughout take P x y=x A,

    A=y V₁ … V_d,     d≥4,     V₁≠x,     V₂=x,     V_d=y.

All other slots are arbitrary.
Let h be the height of A, leaves
of height zero. In particular
h≥d. We use the [whole products](2026-12-14-sole-uniform-brief-products.md#1-products)
with count one on a positive
stack application as in the
[d≥3 proof](2026-12-14-sole-uniform-exits-system.md).
No bottom conditions will be needed.

## 1. A smaller unary alphabet

Recall n_i for P^i P, σ for one
P prefix and J for application
of a rigid term. A value is a
stack n_i or a nonstack σ^p u
on a rigid u, p≥0. Keep the
following rigid names in addition
to J and any inert rigid constants.

    K(i,j)                   i>0, j≥0
    U_p(u)                   p≥0
    Q_j(u)                   j≥0
    Z_p(u), S_p(u)           p≥1.

Q₀ and Z₁ denote the **same**
name. Write D(q,l,t,v) for
A*(X_l,−) through A*(X_{t−1},−)
from outside in, ending in v.
Here X_i=n_i for q absent (–),
and X_i=σ^i q for rigid q.
At l=t use v. Every nonempty
list has rigid value. In A* use
S_p on equal-leaf bottoms of
positive nonstack count p.

Use the following products. A
zero stack adds a prefix. At
positive stack i strip one
prefix from the result and use

    H_i(n_j)     = K(i,j)
    H₁(σ^p u)    = U_p(u)
    H_i(v)       = U₀(D(–,1,i,v))     i>1, v a nonstack.

At a nonstack operator σ^p u use
J(u,D(u,0,p,v)), with the following
exceptions on stack inputs v=n_j.
At p=1 give Q_j(u), and at p≥2,
j=0 give Z_p(u). The equations are

    U_p(u) → A*(n₀,σ^p u)
    Q_j(u) → J(u,A*(u,n_j))
    Z_p(u) → J(u,D(u,0,p,n₀))
    S_p(u) → J(u,D(u,0,p,σ^p u))
    K(i,j) → D(–,0,i,n_j).

These agree with the products
of the [earlier long-list argument](2026-12-14-sole-uniform-window.md#1-products-with-a-delayed-layer)
using p itself to index Z.
Here and below U₀ on a rigid
v always denotes the last stack
layer A*(n₀,v), up to opening.

To check finiteness, retain the
induction on the sum of two
nonstack counts for that case.
For n_i on a nonstack, all mixed
products in the displayed list
use smaller stack indices. On
n_j and a nonstack in either order
for j>0, every nonleaf is a
nonstack of count zero or one.
First compute n_j on nonstacks
by increasing j. For a nonstack
on the right stack n_j now use
induction on its prefix count p.
In the innermost layer the count
of the first input is p−1 and
a nonleaf operator has count
through one. Later layers have
no stacks. This proves termination.
Assignments involving zero have
direct zero and Z clauses and
otherwise use the same products.
At two stacks the K clause is
immediate. This justifies evaluation
of all right sides.

The edits simply expand the
positive-index U and the positive
stack C of count at least two
of the whole products. One can
also check exactness directly.
Represent U by A(n₀,σ^p u), Q,Z
by the corresponding prefix on u
acting on a stack and S by the
square. K uses the stripped
positive stack representative of
[the d≥3 proof](2026-12-14-sole-uniform-exits-system.md#1-counts-products-and-rules).
The same product inductions
give realization by weak steps
modulo the represented terms,
using (P r) s → r A(r,s) once
per layer. At two stacks this
gives the K rule by prefix
cancellation as in that proof.
Conversely the products respect
congruence and the same identity
holds modulo the rules. Thus use
[C121](../research/claims/C121.md)
for unrestricted βη conversion.

## 2. Shape and projections

Write L and F for the left and
right child at an exposed J.
F retains the actual count. All
rule roots open to J. Indeed
the third application on the
spine has rigid result and the
last therefore uses J. Hence

    F(A*(a,b)) = b.                                        (1)

In particular F^i on the list
of i layers gives the actual end.
At nonstack b each layer has
d left choices to its stripped
argument, and at position d−2
the right child is a by V₂=x.
At rigid b all these left choices
are literal J steps. At positive
prefix count the first product
can require a unary exposure.
For a U rule compile that first
product to a literal J if it is
Q or S. No Z on zero occurs
there because V₁≠x. The new
opening then has d literal steps
to its parameter. The only
required Q has positive stack
index through h. This compilation
is valid whenever those Q and
the S rules are active. No other
use of products requires this
edit.

At a positive stack n_j as
second input the first product
is a positive stack action,
the second rigid, and d−1 left
choices reach H_j on the value
of V₁. These assertions include
actual projections from K
openings. In particular K(i,j)
for j>0 reaches such an H_j
after di−1 left choices.
Its operand cannot be zero when
the first input is n_{i−1}.
Only the leaf x at i=1 could
do that. Thus H_j is active
for large j under a restriction
only on K(1,t),K(t,0).

All uses below admit finite
common reducts by the [parallel
reduction proof](2026-12-14-sole-uniform-brief-products.md).
Each unary template has just a
rigid parameter and its root
opening is independent of that
parameter. A common J reduct
gives proper common subreducts
on both actual exposed children.
At a surviving name use the
matching literal root. This
justifies L and F on classes.
At a free unary we can also
take the argument. The compiled
paths ensure a proper common
subreduct on the parameters
of identical unary names whether
or not they open.

## 3. Ground bounds

Keep all unary rules. Limit only

    E_j=K(1,j),    G_j=K(j,0)     j≥1

to j≤H. Treat the low overlap
K(1,0) just by G₁. Measure all
stack indices, K coordinates and
Q indices. There is no bound on
prefix counts or other unary
indices. Write T_i for terms with
all measured indices through i.
On a K opening with m=max(i−1,j)
the measured indices introduced
are at most m+h+1, and at most
max(m,h+1) if i≥2 and j>0.
On a unary opening the original
bound enlarged to at least h+1
suffices. Indeed the mixed
inductions in §1 on a positive
stack add only that index and
smaller ones, including K on
two copies of the stack. At zero
a stack in an argument comes
from a comb of zeros and is
bounded by h. At one zero and
one positive stack each stack
result comes from at most h
increases on a leaf. With two
positive stacks all nonleaves
are nonstacks. The outer lists
use smaller indices. The U edit
uses only the same low indices.

Thus for i≥2h+4 and i≤H, writing
w=h+2, mark just

    E_j, G_j      i−w<j≤i.

Every unmarked active root in T_i
exposes with both children in T_i.
Unlike the [first-x proof](2026-12-14-sole-uniform-ground-prune.md#1-the-two-sets)
there is no preliminary restriction
on positive pairs.

A separate useful consequence
of (1) is that a stack observed
by consecutive F choices from a
T_i representative has index at
most i, even through marks.
At J descend literally. At U one
F gives σ^p u. At Q two give
n_j. At S or Z the first F enters
p layers ending at σ^p u or n₀.
At K the i′ layers from K(i′,j)
end at n_j. Every intermediate
value on these lists is rigid.
On returning to an original rigid
subterm use the same argument.
In particular this works for a
stack observed by F twice, and
also for a single F. It uses
only existing exposures.
