# How far the stack test goes

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 3](2026-12-14-sole-uniform-terminal-orbit.md) · ordinary proof, part 4

Keep the same assumptions. Compare
two values of the final layer

    A*(a,z)

at a=n_g or σ^g u. In the ground
pass allow **all** stacks as z.
In the unary pass fix an arbitrary
upper bound b on the stack z.
In either case the nonstack z
has no restriction. We prove
that equality of the layers implies
equality of z. This extends the
nonstack comparison of part 3.

## 1. Reading the second product

At position d−2 on the left walk
expose the stripped second product.
If z is a nonstack, the right child
is exactly a. For z=n_j, write

    n_j · T_j = σ^{p+1} W_j

as in [part 1](2026-12-14-sole-uniform-terminal-trace.md).
This formula applies except when
j=0 and V₁=y^r x in the ground pass.
We have p=0 at positive j. The
second product exposes

    J(W_j,D_{p+1}(W_j,a)).

Here the delay on a stack uses
an active C since all unary rules
are active in the ground pass.
The right child is rigid, so
cannot equal a.

The exceptional ground product
has stripped term K(g+r+1,g).
Its root right child is the last
slot V_d*(n₀,z′) of its outermost
layer on a rigid z′. A stack there
has index through h, hence cannot
be n_g. Against a positive j
the left comparison would equate
W_j to the long run K(g+r+1,g)
shifted by one. But W_j displays
zero at d−2, even at j=1 since
the last U block on a nonstack
also displays its level. This is
impossible on the shifted run.

In the unary case V₁=y^r x at
zero gives W₀=u. It cannot match
W_j at positive j since that term
exhibits a high observation on u
by parts 1 and 2. In all other
cases with bounded stack indices
we recover j by comparing W_j
using those same parts. To prove
these exclusions one may enlarge
the mixed stack bound as in part 1.
In comparing two nonstacks the
first product uses a nonstack
operand and no such enlargement
is required.

## 2. Positive stack indices without a bound in the ground pass

Suppose 1≤j<k. Write
V₁=z′ M₁ … M_l, l≥1.
On the two positive stacks
n_g,n_j the value T_j is a
nonstack. After dj steps from W_j
we reach its stripped result.
After l−1 more we reach a start
H_t with t=g or j according as
z′=x or y. Indeed the first
product has one prefix, and the
second product, if present, has
its stripped operator as left
child. The same holds at k.
For t≥2 the start is active and
displays a zero at d−2, because
its operand cannot be zero.

Take j≥l+6. If d(k−j)>l+d,
the earlier zero lies in the
zero-free positive blocks of W_k.
This includes its last block. In
that block neither input is zero
and the second is a nonstack.
The first product has a nonstack
right child or a positive stack
as right child. The subsequent
slots cannot produce zero. For
d(k−j)≤l+d use the two runs
at offsets differing by d(k−j).
The later zero falls in the
zero-free interval of the earlier
one, as t≥min(g,j) and we take
g>l+6.

For the remaining j and large k
use the path in part 1 with a
fixed bound b=l+6 on j only.
W_j has at least dj initial L
steps. An equality with W_k,
whose run has k complete blocks,
is impossible for all sufficiently
large k by part 2 §1. Indeed
take the path to its first turn
or endpoint. The fixed-position
and shifted zero tests require
only that **both** run lengths
be large, so in these inequalities
use min(k,g). For all k through
the resulting fixed threshold
use parts 1–2 with that threshold
as b. Increase g again for this
last finite choice. There is no
circular requirement on k.

## 3. Zero against an unbounded positive index

We have handled the exceptional
ground case. Otherwise the two
exposures of §1 at zero and k>0
would imply

    W₀ ≈ W_k,      D_{p+1}(W₀,n_g) ≈ D₁(W_k,n_g).

If p>0 the second equality is
impossible. After dp+d−1 and
d−1 left choices respectively
it gives starts H_g. These come
from the operator n_g in the
innermost layer. Its operand
V₁*(σ^p W₀,n_g) or V₁*(W_k,n_g)
is a nonstack, since it contains
a nonstack x. All outer layers
give d choices. The difference
dp is positive and bounded by
d(h+1), so the shifted zeros
exclude agreement.

If p=0, T₀ was rigid. In the
ground pass it could not have
been a high operator product,
which would have one prefix.
Thus W₀ does not start at an
endpoint of part 1. A term
starting at a turn fails against
a long run by the fixed left
child test, and one starting
with L fails by the same test
or a shifted zero as in §2.
Use the same two choices of
bounds for large and bounded k.
This finishes the stack cases.
