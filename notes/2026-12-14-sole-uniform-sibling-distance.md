# Exact short distances beside a forced match

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-sibling-route.md) · ordinary proof, part 1

Use the [single-target notation](2026-12-14-sole-uniform-address-paths.md)
at a positive tie of either pass.
The only target in this test is
D=Y_{f+e}. Old means D-free. Use
costs (#R,#L) in lexicographic
order, also writing L,R for the
respective unit costs. A cost
on a nonstack ignores its outer
prefix. Use ∞ for no path and
the usual absorbing sum with ∞.

Let δ be the smaller of the two
minimum direct costs from the top
symbols P,Q, as in [transport](2026-12-14-sole-uniform-address-transport.md).
Set r=2(h+1)+2. Use that proof's
threshold with this r.

## 1. A syntactic calculation

For any term t put c(t) equal to
the cost of reaching an **existing**
copy of D by the following rules.

* At D take zero regardless of
  its parameter. Other ground
  names, a stack, or the inert
  parameter have value ∞.
* For J(u,v) take min(L+c(u),R+c(v)).
  Ignore positive prefixes.
* At any other active unary take
  the cost on its parameter plus
  the length of its literal
  left path in units of L. This
  length is d(i+1) for U_{i,p}
  and one for C or S. At an
  inactive unary take ∞.

In particular even a P or Q
root uses just these rules. Its
activation is **not** included in
this numerical calculation. A
contributing parameter path is an
actual projection through the
active opening. Inlining C or S
on such a path preserves this
minimum if the inlined rule is
not P,Q. Its other copies use
at least one R. The same holds
for inlining an active unary root
in a K template, again provided
that unary is neither P nor Q.

Suppose a position t is reached
after at most h+2 right choices
from an old term at the selected
ceilings. Then

    min(δ,c(t)) = min(δ, distance from t to any D root).    (1)

Here distance on the right uses
all actual projections, including
further activations. This statement
is for the term at that position
**before** exposing its root to
take another choice.

Indeed each path of cost below δ
uses at most h+1 further right
choices. The sum of
the two bounds is within r above.
A P or Q hit on this further path
is impossible by the last-visit
bound on the whole path from the
old start. No opening on the
further path can introduce D.
Thus the selected D must have
existed in t. At an active unary
different from D the path must
enter a copy of the parameter,
since there is no D in the formal
template. The all-left path to
that parameter is cheaper than
every other first entry. The
same argument at a J simply takes
the chosen child. This proves
c(t) no greater than the cost of
the path. Conversely every finite
c(t) is achieved by an actual path
to a D root. This proves (1).

In particular (1) gives an invariant
for the two child terms at each
step of a direct minimum address
on P or Q with old parameter. Each
word has at most h+1 right choices
and either child adds at most one.
This use is valid also when P or
Q was reached in a competing term
after some earlier steps. Its own
parameter at that visit is old
by the original bound, so start
again at that term. One may
calculate c in the formal openings,
giving the inert parameter cost ∞.
Indeed replacing it by any old
parameter preserves the calculation
and does not change an exposure
before the selected target on a
direct word.

## 2. Computing c during evaluation

Use [the product formulas](2026-12-14-sole-uniform-brief-products.md#1-products)
with the short counts. At a new
literal D take zero. In all other
products apply the following table
for the cost on the stripped result.
Here U,V denote the input costs,
i the index of a stack operator
and p the count of a nonstack
operator.

| Inputs | Cost |
|---|---|
| two stacks | ∞ |
| stack, nonstack | di L + V |
| nonstack, stack | L + U |
| two nonstacks | min(L + U, R + dp L + V) |

Use the third row when the operator
is rigid too. In the first case
the result can itself be a stack.
In the third case an inert unary
could block access. In using this
table at upper ceilings any inactive
C other than D has bare parameter
and hence U=∞. Likewise in the
second row any inactive U name
has argument cost ∞. Indeed in the
ground pass all unary names are
active and in the unary pass a
high new label can occur only
on the bare formal parameter.
Use [the high-count proof](2026-12-14-sole-uniform-address-transport.md#1-a-bound-on-changes-of-parameter)
for each opening, and the fixed
stack restriction in the unary
pass. S labels are always active.

For two nonstacks the operator
is visible by L and the operand
by R followed by dp left choices.
All other entries into either
formal operand have extra right
choices. This is [the address
calculation](2026-12-14-sole-uniform-address-paths.md#3-exactness-of-the-list).
At a designated S the same formula
holds since the two costs coincide.
No new D can arise in the internal
layers on two nonstacks. These
observations prove the table.

In these calculations use the
unedited rule forms. All edits
actually made on a direct route
have the interpretation in §1.
The only activations on a selected
route that supply new copies of D
are at the starting source. For
this initial calculation give zero
to **every** literal D. For partial
exposures later on, by definition
of directness the rules being
opened cannot supply another D.

## 3. The right child of a nonstack product

At an application on a selected
route with nonstack operator
σ^p u, the left child is u.
The right child is the operand
v when p=0. At p>0 it is D_p(u,v)
in the product notation, a
sequence of layers. This includes
the openings of C or S here. We
need the shape and cost of that
right child even when only the
left child is used to reach the
selected copy.

At p=1 evaluate A*(u,v) directly
by §2. At p≥2 first evaluate

    z = A*(σ^{p−1}u,v)

by §2. This is a nonstack, even
if v is a stack. Put α equal to
the cost to the first input on
two rigid arguments of A, using
the product table with input
costs 0,∞. Then the whole right
child is rigid and for p≥3 its
cost is

    min(α+c(u), d(p−1)L+c(z)).                             (2)

In fact on two nonstacks of counts
l,q each layer is rigid. Its cost
is the minimum of the two input
costs plus their respective costs
of entry. To the second input
the cost of entry is d L by the
left path. This is also immediate
from §2 on the spine, even at a
designated square. To the first
input the entry cost is at least
α. Every product has nonstack
inputs here and the only changing
contributions in the table are
added left choices from positive
counts. At counts 0,0 the cost
is exactly α. If p≥3 the outermost
layer is such a layer and gives
(2). If p=2 the second input
of the outermost layer can have
a positive count q. Its first
input is rigid. Use the **actual**
entry cost at 0,q in place of
α in (2) in that case.

This computation is for products
on the route after the initial
activation. Thus the first layer
on a stack does not introduce D.
For a C giving the initial Q use
the prescribed boundary evaluation
instead, including the zero costs
of the new D occurrences. The same
applies to a product whose stripped
result is D itself. Stop there
without opening it.
