# Orbits in place of stack returns

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-duo-route.md) · ordinary proof, part 1

Take A=y V y. Use the
[first-return procedure](2026-12-14-sole-uniform-exits.md)
whenever it applies. Thus a
positive tie remains in at least
one pass. In particular V
contains x y, y x and a product
with nonleaf operator. Indeed
(y^j x) y at j≥2 must occur.
If this were the whole spine,
V would be y^{j−1} x and x y
would be absent. Thus it occurs
inside V. Neither
mixed bottom is supplied by
the two outer applications.

Use the [two-bound products](2026-12-14-sole-uniform-spaced-products.md)
with d=2. Recall n_i for the
stack, σ for one prefix, J
for exposed application and
H_i for the stripped action
of a positive stack. Write
V(a,b) for evaluated V and
use the analogous convention
for A.

## 1. Products

V(a,b) is always a nonstack.
With one nonstack use absorption.
At positive stacks use any
application. With just one
zero stack use the mixed
bottom with positive operator.
At two zeros use the product
with nonleaf operator. Its
operator cannot be zero.
These arguments include
special values in the two
symbolic systems, of their
respective sorts.

Thus A(a,b) is rigid. At
ordinary nonstack b the first product
is rigid, and the second
attaches b literally. Its
two left choices reach the
stripped b. At a bare special
h_c the first product is raw,
so only the first L is used
before specialization. At positive stack
b the first product is a
prefixed nonstack. At zero
it is a nonstack with at
least one prefix. In both
cases the second product
is rigid. This gives the
shapes needed for the product
inductions and both directions
of comparison, exactly as in
the original products. For
clarity at a positive stack
acting on a nonstack the
result has one prefix and
the displayed H of those
products. An action on a
positive stack by a nonstack
uses a first layer with its
operator count decreased by
one, then two nonstack inputs.
The rule on zero is immediate.
These termination arguments
do not count a third spine
application. C121 applies as
before. The original measured
and ordinary level estimates
use the same mixed cases.

At U the first product on
n₀,σ^p u is now always a literal
J since V is a nonleaf with
nonstack value. An S on this
spine would require the two
leaves to be identical. In
particular the U path is literal
without an edit. At K(1,j)
inline its outer Q_j or Z once
to give a literal J, as in
[the first-return equations](2026-12-14-sole-uniform-exits-system.md).
The possible Z here at j=0 has
low index. Include this edit
before choosing unary bounds.
In the ground pass all unary
rules are active.

## 2. Positive and zero orbits

In the ground pass all these
equations are available. For
unary exclusions use the full
ordinary unary system with the
fixed ground restriction. A free
name under a smaller ceiling can
only stop a path. In the following
F is the actual right choice.
At j>0 write

    f_j(u)=H_j(V(u,n_j)).

Then

    A(a,n_j) = Q_j(H_j(V(a,n_j))),
    L Q_j(u) = u,    F Q_j(u) = Q_j(f_j(u)).              (1)

At zero write V(a,n₀)=σ^c u.
Then

    A(a,n₀) = Z_{c+1}(u),
    L Z_t(u)=u,      F Z_t(u)=D(u,0,t,n₀).               (2)

In particular Q₀=Z₁. Both
right walks give rigid results
forever. For (2), t successive
rights lead to A(σ^{t−1}u,n₀),
another Z. The new index is
a fixed small number. Indeed
the count in V(σ^i u,n₀) is
independent of i≥0 and u.
Zero adds one, a positive stack
acting adds the single prefix
to a rigid result, a nonstack
acting gives a rigid result.
Only a right comb of zero
operators ending in x could
preserve the incoming count
at the root of V. This is
excluded. A fresh Z in (2)
has index through h+2, also
on stack first inputs.

## 3. Bounds through arbitrary right walks

In ground estimates allow
stripping after each F. In
unary estimates require rigid
intermediate values. At J
descend literally. At U or
S recover the original nonstack
by one F or by following its
list, since every layer on a
nonstack attaches that input
literally. At K(i,j) after
i−1 choices we reach (1)
or (2) with a=n_{i−1}. At Q
and Z use the same orbits.

With a measured bound B≥2h+4
on ordinary stack, K and Q
indices a consecutive right
walk increases the bound by
at most h+1. In (1) only
indices at most max(j,h+1)
arise outside the incoming
parameter. In (2) after the
initial occurrence, all new
stack indices are through
h+1. In both cases all old
parameters are used opaquely.
These are the mixed product
estimates applied to one
iteration. They can be iterated
without accumulating a cost.
The same is true on a symbolic
walk until a raw or Y, even
on Q with special positive
index. There use the symbolic
f_j with its immediate high
left action. Each left choice
costs at most h+1 by the
original estimates. At the
K(1,j) edit (1) introduces
no further high indices.

For unary estimates choose
g₀ as in [the prefix argument](2026-12-14-sole-uniform-final-y-prefix.md#3-the-cost-of-testing-a-parameter)
with the retained ground bound
b, enlarged to cover all f_j
for 1≤j≤b on an opaque input
and the finitely many zero
transitions at indices through
h+2. A right walk costs at most
g₀. In (1) all subsequent f_j
are low templates. In (2)
the first delay on u adds
levels through its old index
plus the original opening cost,
with any high levels directly
on u. Further iterations are
at the bounded indices just
included in g₀. Thus the
absolute, proper-subterm and
specified-base estimates of
the prefix argument hold.
They hold also for ordinary
levels on a symbolic walk
until raw. A left walk still
costs just g₀ by the parameter
paths. In particular use
g≥(20h+100)g₀ as before.
