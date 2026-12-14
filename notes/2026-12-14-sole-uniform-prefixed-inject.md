# A layer with an extra prefix still determines both inputs

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-prefixed-route.md) · ordinary proof, part 1

Use [the layer presentation](2026-12-14-sole-uniform-layer-values.md)
and [the repeated last slot](2026-12-14-sole-uniform-repeat.md).
Write

    A=C e f … f,    C=y V₁ V₂,    {e,f}={x,y},

with s≥1 copies of f. Take V₁ a
right comb and V₂ arbitrary. Write
0 for n₀. In the ordinary system
or **either** separate system,
with any ceilings, we prove

    B(a,c) ≈ B(a′,c′)   implies   a≈a′ and c≈c′.

There is no assumption on the sizes
or prefixes of the four arguments.
Here ≈ denotes equality in the chosen
system. J^i(u,v) means i successive
applications with right child v,
starting at u. All equality statements
between values use the value equations.

## 1. Two kinds of opening

Call a layer prefixed if C(a,c)=σt
for rigid t. This happens exactly at
c=0 with V₁(a,0) a stack, counting
a special value h_i in G as a stack.
In fact the first product is then
a positive stack, with the analogous
special-operator product in G. Its
product with V₂(a,0) is singly
prefixed. A different first product
is a nonstack, or a special value
in U which behaves as a nonstack.
Thus in all other cases C is rigid.
Call these layers ordinary in shape.
The openings are

    ordinary shape    J^s(J(C(a,c),e(a,c)), f(a,c)),
    prefixed          J^s(J(t,B(t,e(a,c))), f(a,c)).

The identity of the prefixed case
uses exactly one layer in the product
with σt. Both values still occur,
possibly inside a B. In particular
opening never discards an operand.
Specialization to a sufficiently
large stack in G or prefix in U
preserves these two shapes. The
level, sort, commutation and
common-reduct arguments of the
earlier presentation need only
rigidity at the end and the literal
occurrences. A product on a special
value in U has rigid R result.

For j<s the P_j of the repeated-slot
proof still work, including on
inactive layers. Write F=P₀. At
a literal J offering s left positions
write E for the test at depth s,
that is P_{s−1} of its left child.
Use E at a B only through an actual
opening for now. It gives e in the
ordinary shape and B(t,e) in the
prefixed case. Equality of two
exposed J terms preserves this E
test. Each such test is a literal
subterm on a J. In particular F
always strictly decreases the minimum
size of a representative.

For a common surviving B the operands
agree by the common reduct. Thus it
suffices to consider two active B
roots with equal openings. By F
the last operands agree. At two
ordinary shapes E gives the other
operand. At two prefixed shapes
with f=x the other argument is
already 0, and with f=y use F
of B(t,e) to get e. It remains
to exclude a mixed match.

## 2. Last slot x

Let the prefixed layer be B(a,0).
The opposing layer has the first
argument a up to equality, which
we may use literally since the
sort tests are invariant. Its second
argument is

    c′ ≈ B(t,0),        t ≈ C(a,c′)

by E and by the equal left children
at that position. Thus c′ is rigid,
and

    t ≈ J(J(c′,V₁(a,c′)),V₂(a,c′)).                     (1)

If V₁(a,0) was a special stack in
G then t has the inert R root,
impossible. Otherwise for some d≥0

    V₁(a,0)=n_d,       t=B(0,v),
    v=D(–,1,d+1,V₂(a,0)).

As f=x, F(t)=0. By (1) we must have
V₂(a,c′)=0, forcing V₂=x and a=0.
In fact no product can give 0 and
c′ is rigid. Thus d is the height of
V₁. At d>0 the rigid v has F(v)=n₁.
At d=0 we have v=0.

The root of t is active since (1)
holds. If v is rigid its exposure is

    J^s(J(C(0,v),v),0),       F(C(0,v))=0.

If v=0 its exposure is

    J^s(J(t,B(t,0)),0).

By (1) the term after two left choices
must agree with c′, of F value t.
For s>2 that F value would be 0.
For s=1 it would again be 0, at
C(0,v) or at t. For s=2 it is
v in the rigid case, impossible
since F(v)=n₁ and F(t)=0.
In the zero case it is B(t,0)≈c′,
which would imply c′≈t although
F(c′)≈t and F(t)=0. This excludes
all mixed matches with final x.

## 3. Last slot y

Compare the prefixed B(a,0) with an
ordinary-shape B(a′,0). We have

    a′ ≈ B(t,a),      t ≈ C(a′,0).

In particular a′ is rigid. V₁ cannot
use only y as then both shapes would
be prefixed. Write y^λ u for λ
applications of y as operator,
starting from u. There are two cases.

| V₁ | u below | Necessary for prefixed shape |
|---|---|---|
| y^λ x | a′ | a a stack, possibly special in G |
| y^λ(x R′) | J(a′,R′(a′,0)) | a=0 |

In the second line R′ is a right comb.
Indeed x as operator must give a
stack in the inner product, requiring
the operator 0. In both cases

    t ≈ J(u,D(u,0,λ+1,V₂(a′,0))).                         (2)

Again a special stack result in G
at V₁(a,0) is impossible by the
inert root of t. Consequently write

    V₁(a,0)=n_d,       t=B(0,v),
    v=D(–,1,d+1,V₂(a,0)).

By F and (2), v is rigid. Hence t
is active with exposure

    J^s(J(C(0,v),0),v),
    C(0,v)=J(J(v,V₁(0,v)),V₂(0,v)).

In particular t cannot agree with
v by strict descent under F.

### V₁ ends at the first x

Here u=a′, with F(a′)≈a a stack.
If s≥2 the left child of t has
F value v, impossible by (2).
At s=1 its F value is 0, forcing
a=0. Thus

    J(C(0,v),0) ≈ a′ ≈ B(t,0).

This last layer is of ordinary shape
since t is rigid. It must be active
in this comparison. Project left
to obtain C(0,v)≈J(C(t,0),t).
Now J(v,V₁(0,v))≈C(t,0), whose
left child is t by the first line
of the table at the rigid input t.
This contradicts v distinct from t.

### V₁ has an x operator

Now a=0, F(a′)≈0 and two left choices
from t must give a′ by (2). This
already contradicts F(a′)≈0 at
s≥3. At s=1,2 those two choices give

    s=1       C(0,v),
    s=2       J(C(0,v),0).

The opposing a′ is B(t,0) up to
equality. It has ordinary shape
and is active, since the displayed
terms are J. Hence V₂(0,v)=0,
using F at s=1 and P₁ at s=2.
Thus V₂=x.

At s=1 the F value of the left
child of t is 0. By (2) this forces
R′(a′,0)=0, hence R′=y. Thus
d=λ+1. Applying F exactly λ+1
times to v gives 0 by the definition
of v with V₂=x. It gives a′ instead
by (2) and F(t)≈v. This is impossible.

At s=2 compare

    J(C(0,v),0) ≈ a′ ≈ J²(J(C(t,0),t),0).

Two left choices give
J(v,V₁(0,v))≈J(C(t,0),t), so
V₁(0,v)≈t. If λ=0 then V₁(0,v)=σ R′(0,v)
cannot be rigid, impossible. If λ>0
it has left child v. Thus the left
child of t agrees with v. But that
child is J(J(C(0,v),0),v), forcing
F(v)≈v, again impossible.

This proves injectivity in both orders.
In particular the presence of a
prefixed B presentation excludes
every ordinary-shape B presentation
of its class. Whether such a presentation
exists is a mathematical predicate.
We will use it [only in proofs](2026-12-14-sole-uniform-prefixed-project.md).
