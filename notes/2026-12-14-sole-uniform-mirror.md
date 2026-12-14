# One fixed tie defeats every fixed inspection depth

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-mirror-route.md) · ordinary result

For a single **fixed letter**, the [two-child
test](2026-12-14-sole-uniform-window.md)
can fail at every finite choice of its depth
bound. The candidate in this example really
is different from the competing source.
A longer projection depending on the stage
proves a uniform separation and gives a βη
decision including divergent comparisons.
This strengthens the [varying-letter
example](2026-12-14-sole-uniform-depth.md).

## 1. The letter

Use the following trees, with powers
denoting right combs.

    a = x y,
    S = ((x² y) x) ((x x) (x y)),
    T = ((y² x) y) ((y y) (y x)),
    V = (a T) (a a).

Take P x y=x A with A=y x S V. Thus d=3.
The tree S here is unrelated to the unary
square names S_p. The variables in T are
the interchange of those in S.

The [two-square table](2026-12-14-sole-uniform-both.md#3-numerical-test-for-both-columns)
has C=2, A₀=1, R=1, G=0. Indeed put

    j=i−1,      u=i+1,      v=i.

On E, x is zero and y is high j.
On F, x is high j and y is zero.
The operator and operand of S at E give
respectively (u,0) and (1,v), the two marks
X,Y. The initial y x gives (j,0). In T
the only possible high records are (j,0)
and (j,j). Its value is a star. In V
the only further record is (i,i) from
a a since a itself has numerical value i.
In F interchange S and T, with the initial
y x now numeric i and a recording (j,0).
The second product of the spine at F has
a star operand. Every marked pair for this
row occurs in T, with one mark of each kind.

Use the [slot proof](2026-12-14-sole-uniform-slot.md)
in its two applications at a large stage i.
In E one can choose X in S, with no turn
into the operand of a high numerical operator.
This passes. In F both marks are in the
same part ending at V. For either mark
the route inside V starts with one operator
choice, then turns toward T in a T. At
this turn a has type K(j,0), g=0 and
s=d−2−g=1. The E slot required for the
chosen mark is S and contains it. The earlier
turn test also fails for X here. There is
no other star turn towards an operand
before X. For Y the further turn toward
the operand in T has operator of type
K(i+1,0), which is not a candidate.
Thus the same single position remains
for each choice in F. It is the root
of V(F), one left choice before the
turn in a T, in both comparisons.

## 2. A shared product

Use all the exact products and openings
of [§1 of the two-square proof](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself).
Write X,Y for the actual missing symbols,
on r in the unary application. Put
Z(t)=Z_{t−1}(r) with t≥2. Use the same
rigid parameter r on the two sides by the
reset argument. Put

    c = a(F) = (y x)(E),     M = S(E) = T(F),
    D = c · M,               N = a(E).

These are actual identities in the products.
The square in T(F) uses a stack y=n₀.
Every displayed product is ordinary, with
the designated square convention already
used inside the V arguments where required.
The following table gives the values.

| Application | c | M | N |
|---|---|---|---|
| Ground | σF_j | (σX) · (σY) | n_i |
| Unary | Z(j) | J(X,σY) | σ^i r |

Both M and D are rigid. The required
comparison is between

    V(F) = J(D,c · c),     E opening = J(D,V(E)).

Indeed V(E) is the product

    (N · T(E)) · (N · N).

The second occurrence a a is ordinary
even when a denotes a prefixed nonstack.
It is not a designated bottom y y.
The term b=T(E) is a rigid nonstack.
For example y² x there has a nonstack
value, applied next to y, giving a rigid
operator for the entire T.

## 3. Agreement for every fixed depth

Here and below a projection goes to a
corresponding child of J after exposing the
root, and strips a nonstack before further
choices. Prefix and stack observations
are made before stripping. Use also the
conditional later-tag check of §3 of the
two-child proof. The question is whether
these observations can exclude the match
of V(F) against the E source, *before*
using the extra argument of §4 below.

A useful common-context fact is the following.
Suppose two rigid expressions have the same
syntax except that some rigid holes contain
different terms. An observation cannot depend
on those differences until the projections
reach such a hole. In fact prefix counts and
sorts are fixed by syntax. An exposed choice
on a template that is not itself a hole
commutes with substitution at rigid holes.
Opening a name may copy the holes. Until
reaching one the literal root code is fixed
as well. Consequently a bound excluding
all differences through depth L on each
pair inserted in corresponding holes works
through depth L for the whole pair.

More specifically a common layer A*(w,h)
on a rigid hole h always has J root. It
begins with J(h,w) and attaches S and V.
It costs at least one projection to reach
any copy of h. In a common sequence of m
such layers on different rigid ends the
first possible observation of a difference
has depth at least m. This uses induction,
and is true for paths of arbitrary directions
even if one of the arguments to a layer
uses h repeatedly. The earlier roots in
this argument have only the literal tag
of the common template, not a tag inferred
from equality to another expression.

### Ground application

The two right children are

    J(F_j,A*(F_j,σF_j)),
    J(H_i(b),A*(H_i(b),σK(i,i))).

Use the delayed layers of the two-child
proof. After exposing the initial product
of each one, F_j, H_i(b) and K(i,i)
share the first j−1 layers

    A*(n_k,−),     k=0,…,j−2

on rigid inputs. At F_j the next layer
is A*(n_{j−1},n₀), rigid at d=3.
The two others have at least that many
complete layers as well. In H_i the
outermost U₀ on a rigid input exposes
exactly the required layer. Before
exposure none of the three roots has
a later tag. F_j is earlier, H_i starts
with a unary symbol, and K(i,i) is a
positive noncolumn. Thus the observations
agree at all depths <j−1 on each required
pair of holes. The displayed children and
then the two whole terms agree to at
least this depth by the context fact.

### Unary application

Now the two right children are

    J(Z(j),Z(j)),
    J(J(r,D(r,0,i,b)), J(r,D(r,0,i,σ^i r))).

The four-argument D here denotes a delay,
unrelated to the common second product.
The first line holds because c is rigid.
Z(j) exposes J(r,D(r,0,j,n₀)).
Each of these delays begins with the same
j−1 layers A*(σ^k r,−) on rigid inputs.
The following layer in the Z delay is rigid.
The label Z(j) is earlier. This gives
the same lower bound on the depth of a
difference. The comparison stops at a
formal hole r. The lower bound also applies
to full shape observations after substitution
of any one r on both sides.

At the initial matched position E is a
current source and V(F) has literal J
root. Their left branches after exposure
are identical. Hence for any fixed L, at
all sufficiently large i the paired test
through depth L cannot exclude this
intervention for **either** choice in F,
in either application. The extra dN skip
of the two-child proof concerns an
intervention on the E route. Here both
candidate interventions are on F routes.
This is one letter for which increasing
the fixed depth search forever would
not resolve the F test.

## 4. A decision using the length of the run

On the ground follow right then left in
the paired terms. It would be necessary
that F_j≈H_i(b). The second long run of
F_j starts at offset dj−2 of its left
trajectory. Its compulsory zero is at

    dj−2+d−1 = di−3.

The rigid b gives i complete layers in
H_i(b) with the observations W₀ through
W_{i−1}. There is no zero at this offset.
It lies between d and di−1 inclusive.
Use the full observations as in
[the alignment proof](2026-12-14-sole-uniform-spacing.md#size-convention-and-alignment).
This excludes the match on the ground.

In the unary application right then left
would give Z(j)≈J(r,D(r,0,i,b)).
Take the right child of each and make
dj−1 further left choices. The Z child
arrives at r by [the formula for c₀](2026-12-14-sole-uniform-direct.md#3-two-bounded-observations-after-the-ground-cut).
On the other side each layer has a rigid
second input. We are at its first product
in the layer numbered j−1. This gives

    r ≈ J(D(r,j,i,b), σ^{j−1} r).

The [high right return exclusion](2026-12-14-sole-uniform-turns.md#4-two-observations-in-the-unary-system)
rules this out once j−1 exceeds the
calculated ground bound. The test holds
in the full unary system with the ground
restriction retained and hence excludes
the equality at the ceiling too.

Use either of the F marks. Its only
possible intervention has now been
excluded in each application. The
last-visit proof, the two descending
inductions, finite restriction and [C121](../research/claims/C121.md)
give the claimed decision. The long move
has a simple description, although its
length grows with i. This refutes a
bound on the **number of individual
projections** in that particular test.
It does not refute a finite number of
symbolic moves skipping entire runs.
Can those moves suffice more generally?
The [one-letter question](../research/questions/Q005.md)
is open.
