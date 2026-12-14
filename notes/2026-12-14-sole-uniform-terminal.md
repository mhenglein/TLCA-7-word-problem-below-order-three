# Long operators cancel even on divergent words

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-terminal-route.md) · [review](../reviews/sole-uniform-terminal.md) · ordinary theorem

Let

    P x y = x A,       A = y V₁ … V_d,
    d≥3,    V₂=x,     V₁ a nonleaf containing x.

**Cancellation.** One can compute G
from the letter alone such that
for all g≥G and all finite application
trees r,s,t on P and variables,

    (P^g r) s =βη (P^g r) t    iff    s =βη t.

Powers are right nested. Conversion
is unrestricted. There is no bound
on r,s,t and no normalization
assumption. This reduces the size
of these comparisons. The [general
problem](../research/questions/Q005.md)
is **open**.

## 1. The last layer

Use the [first-return presentation](2026-12-14-sole-uniform-exits-system.md).
Its products and equations are
valid here also without the mixed
bottom assumptions. The d≥3
argument there needs only that a
third product is rigid and that
V₁≠x to expose C on the U path.
Variables are additional distinct
inert rigid constants. In the
representative proof they stand
for themselves, and the contraction
and product calculations are
unchanged. Thus [C121](../research/claims/C121.md)
gives the same equivalence for
open words.

For large L the map on values

    z ↦ A*(a,z),        a=n_L or a=σ^L u

is injective modulo the equations,
uniformly in rigid u. For stacks
in a fixed range use [the first
path](2026-12-14-sole-uniform-terminal-trace.md)
and [its invariance](2026-12-14-sole-uniform-terminal-read.md).
For arbitrary nonstacks use
[the period argument](2026-12-14-sole-uniform-terminal-orbit.md).
[Part 4](2026-12-14-sole-uniform-terminal-stacks.md)
combines these and removes the bound
on stack inputs in the ground pass.

Here is why the bound on stack inputs
can also be dropped in the unary test.
Allow all mixed rules with the chosen
two unary ceilings and any ground
restriction, including all ground
rules. The proofs involving counts
use only the 4B bound on ground
openings, which is independent of
all stack indices. For arbitrary
j>0 the trace of part 1 still exists.
On a positive stack and a high
nonstack, the only stack in a slot
is the literal stack assignment.
Subtree prefix counts apart from
the high leaf are through h+1.
The left child at a right turn has
counts through 4B even at arbitrary
j. Total left length may now grow
with j.

The part 2 unary exclusion of L
against R or an endpoint is uniform
in all j. Indeed the remaining path
from the L child has at most h+3
right choices to a high observation
on u. Its left length is irrelevant.
Only the exclusion of R against a
high operator used m₀. To distinguish
positive j it therefore suffices to
use the **strict increase of the
initial L length alone**. For zero
against j>0 the initial length at
zero is bounded by m₀ computed
with b=1. If dj>m₀ this again
suffices. Use the bounded result
with b=m₀+1 for the remaining
cases. The exception V₁=y^r x
at zero uses just the high
observation as in part 4.
This proves the assertion including
the full unary system.

In particular the bounds are finite
algorithms. In part 4 take the
small-j bound first, the run
threshold next, then the bounded
comparison at that larger fixed
bound. In part 3 the finite list
uses P₀ computed before g. Use
the maximum of the resulting
thresholds, including the two
unary choices here, and increase
by one for G. Conditions on low
rule activity hold automatically
in the full system.

## 2. Removing layers

At n_i acting on z, i≥G, strip
the one prefix. Upon opening, the
result is the i layers with first
arguments n₀ through n_{i−1}
from outside in. At σ^i u acting
on z take the right child instead.
The layers now use σ^l u at
0≤l<i. These are the [product
identities](2026-12-14-sole-uniform-brief-products.md#1-products).
Every layer is rigid. The first i−1
have rigid second input and use
d left choices to recover it. Thus
equality of products gives equality
of the final layers, and §1 recovers
z. This applies also at the respective
ceilings of the two passes above,
with the bounds on low activity.
A free outer K or C must be matched
by that same free name and then
the stack input already agrees.

The argument r evaluates to a stack
or a nonstack. After g prefixes
its level i is at least g. Thus the
preceding cancellation proves the
forward direction. Congruence gives
the converse.

For unequal large levels with the
same base, in the **full system**
one may consequently cancel the
shorter common action and retain
the surplus layers on the longer
side. The very same test works at
fixed ceilings when the products
being compared both open. In that
case compare their exposed lists
and use §1 directly at the last
common level. This does not require
using a new K or C rule for the
shortened application.

## 3. A consequence at the equal-growth boundary

In [the second-slot test](2026-12-14-sole-uniform-second-run.md)
consider the reverse direction, a
required hit of Y_f on the way
from X_m, after d−1 left choices.
In the unary pass the parameters
agree by the free endpoint. In
either pass the necessary comparison
is

    high_m acting on V₁*(n₀,high_m)
      ≈ high_{f+1} acting on n₀,

with high_i=n_i or σ^i u. In the
ground pass restore one prefix
on both stripped results. Both
products open. The first has
operand different from n₀, and
the second is at the active
ceiling. At a sufficiently high
stage §2 applies.

* For m>f+1 this would compare a
  rigid layer to n₀. At equality
  of levels the operand would
  have to be n₀. Both are impossible.
* For m<f+1 the first operand must
  equal the f+1−m remaining layers
  on n₀. In particular it must
  be rigid. If the operator of V₁
  is a right comb of x's, including
  a single x, this fails in both
  passes. Its value is then a stack
  acting on an operand, always giving
  a stack or a positive prefix.

Thus under either exclusion the
formerly exceptional reverse unary
prefix is also impossible. Use the
same [joint deletion](2026-12-14-sole-uniform-address-transport.md#4-joint-deletion)
if such a match is required. When
a residual comparison is still
possible, can the cancellation be
used to move an entire comparison
to smaller ceilings?
