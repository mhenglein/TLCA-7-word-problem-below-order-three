# Consecutive rights on the ground

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-rightmost-route.md) · ordinary proof, part 1

In the [two-bound theorem](2026-12-14-sole-uniform-spaced.md)
keep d≥4, V₁≠x and V_d=y. In
place of the earlier literal x
require just that the **rightmost
leaf** of some V_t be x. Allow
t=1. Use all the products and
bounds in [part 1 there](2026-12-14-sole-uniform-spaced-products.md)
except the observation using V₂=x.
We verify the necessary replacements
for parts 2–4.

## 1. A right walk

At every choice F keep the
actual result, stripping positive
prefixes before continuing to
another choice. Stop on a stack.
The argument bounding the observed
stack indices in part 1 §3 still
works. In U and S the return
after stripping is to the original
rigid parameter. All delays go
to their actual ends. In particular
the right walk from a ground
symbolic image at bound B, even
with Y or raw, can only display
stacks through B or at least N,
as in [part 2 §3](2026-12-14-sole-uniform-spaced-ground-read.md#3-an-intermediate-range).

Here is the cost of recovering
an operand of a product by these
choices, whenever needed openings
are active.

* From n_i on v at i>0 strip
  the one prefix and take i rights.
* From σ^p u on v take p+1 rights.
  This includes the designated
  square on equal inputs.
* From zero on v one gets a
  prefixed v with no choices.
  On a nonstack it has the
  same stripped value. On a
  stack the index increases.

The first two clauses use the
final y in each layer, including
the innermost. In the absence of
an opening one can only lose
observations.

Consider a complete block at
positive level l, on a rigid
second input z. Down the right
spine of any slot the result
of every nonleaf is a nonstack
of count zero or one. Its operator
is either n_l or a nonstack.
Hence at the slot with rightmost
leaf x, starting with F at position
d−t, there is a computable number
R(l) of consecutive rights giving
n_l. It is at most

    1+h(l+2).

This includes the first product
at t=1 since z is rigid. The
only possible K with both
arguments stacks here is K(l,l),
always active for l>1. At l=1
it is active for H≥1. Any use
of a nonstack operator on a
stack also has its required
opening.

For **any** fixed length r of
positive right walk starting
within that block, if at least
r further whole layers remain,
the only possible stack result
is n_l. Indeed at any slot ending
in y these choices lead into z,
and it takes at least r more
rights to see the terminal
operand from z. Moreover at
r=R(l) the set of positions
giving n_l within the block is
nonempty and independent of z.
All counts on the right spines
depend only on the shapes of
the arguments. Write e_l for
the last of those positions.

A separate observation is useful
at U_p, and at the start of
H_i with i>1. At position d−t
one can observe a stack of index
through h by a finite positive
right walk. The first input is
n₀. Follow the same right spine.
An increase at zero is through
h in total. Stack operators
there are low and the needed K
are active for H≥2h+4. At t=1
the first operator may have
count p, so include p additional
rights. Its operand cannot be
zero since V₁≠x. More generally
on this spine the operand at
a positive stack application
can be zero, but only a low G
is then needed. The observation
works for **every** p. Its length
is computable given p and is
independent of the parameter.

## 2. Excluding fixed terms

A run means the exposed H_i
on any operand. Its first i−1
blocks use levels 0 through i−2.
In Y use levels 1 through N−2.
Any fixed finite set of terms
fails to match sufficiently long
runs or Y images, even with a
fixed bounded displacement on
either side. We give the details
since a single right choice no
longer suffices.

For a displacement into the
fixed terms take their bounded
left derivatives with all rules,
including the resulting terms
in the finite set. An absent rule
at an actual ceiling can only
shorten that walk. For a shift
into the long blocks write D
for the allowed bound. Take C
above h+2 and all measured indices
in the fixed terms. Choose k
above 2C+2h+10 and D+5. On the
long walk an observation n_k
is required in block k, by R(k)
rights. Consider the matching
left walk of the fixed term.

Before encountering a U or a
K with first index >1, n_k
cannot be displayed by **any**
number of consecutive rights.
Indeed J,S,Q,Z descend on the
left to subterms with the bounds
of §1 for their observations.
At K(1,0) the opening uses only
indices through h+1. At K(1,j)
with j>0 the first d−1 choices
have observations through j+h+1,
by part 1's measured bound and
§1 above. Then we reach H_j on
V₁ evaluated at n₀,n_j. At
j=1, a next K(1,j′) has j′
through h+1 since each increase
comes from zero. Otherwise this
is the required encounter. This
proves the assertion also through
repeated visits to small names.

For each encounter up to d(k+1)
choices on the fixed walk compute
the length in §1 of the observation
through h. We need only the first
encounter. The finite calculation
can use full exposures. Take J₀
larger than all these lengths.
Take the run long enough that
through d(k+1)+D+d choices the
long blocks still have more than
J₀+R(k) further layers. This
excludes any first encounter at
a corresponding long level above h.

For an encounter at a lower level
including the initial block we
must restart the test. To do so,
**first** take the fixed derivatives
through d(h+2) more choices and
include them before choosing C,k.
Begin the encounter argument at
that distance, where the long
level already exceeds h. The k
observation is still ahead. All
bounds are now on finite data.
This proves the fixed-term test.

## 3. Starts and shifts

Use [part 2](2026-12-14-sole-uniform-spaced-ground-read.md)
at any fixed B. On a symbolic
left walk before raw, Y or pure
K, observations of a stack by
any number of consecutive rights
are through B or at least N.
At a J this is §1 on the image.
The same applies at a residual
of an ordinary U or other unary,
using the bound in part 2 §1
and the literal specializations.
At K(i,h_c) the first di−1
choices are still symbolic up
to the raw at their endpoint.
They use only low or special
indices in their expressions.
This proves the stated gap.

Choose k>B+5, also well above
any fixed displacement. The
observation n_k by R(k) rights
forces a first event within
d(k+1) plus that displacement.
For the finite list of pure K
through B apply §2 with this
new displacement bound. To
compare any two long starts
at bounded displacements, choose
a fresh level beyond the new
displacement bound. Denote that
level again by k. Use block k
far enough ahead on both. Its **last** n_k at
length R(k) has fixed offset
e_k. On a run it is at dk+e_k,
on a Y at d(k−1)+e_k. These
positions must coincide. Indeed
take lengths large enough that
both walks have R(k) spare layers
through the later position, with
both already in positive blocks
at the earlier one. No positive
level other than k can give n_k
there. This gives exact alignment
of two runs. It also excludes a
Y matching an extended expression
whose first event is a run or
a later Y, since either places
the observation strictly later.
Thus part 2 §2 holds with the
new tests. The intermediate
range in its §3 first uses the
original F path to the end,
then only these first-event and
fixed-term tests. For C use
enough layers for that first
event, including the pure K
exclusion, and then enlarge N
for the finite exclusions as
before.

In [part 3 §1](2026-12-14-sole-uniform-spaced-ground-lower.md#1-intermediate-positions)
the E_j exclusion is unchanged.
For G_j at a proper position
of the N layers, choose k>B+5
and put

    D = d(k+R(k)+4).

If at least D left steps remain,
use the **later** run's observation
n_k at dk+e_k from that position.
The earlier run is now strictly
past its last such observation
and has enough spare layers,
impossible. This applies also
starting at layer one, whose
corresponding observation is
still earlier. If fewer than D
steps remain use the bounded
displacement test against the
plain endpoint as before. All
these bounds are fixed before
choosing N. Thus the proper
intermediate positions are
excluded, including the start
of the shortened list.

The remaining lowering, context
and rank arguments in parts 3
and [4](2026-12-14-sole-uniform-spaced-ground.md)
use the actual final y, these
exclusions and the original
literal left paths. They give
the same effective ground bound
with the revised thresholds.
This conclusion assumes no
condition on the rightmost x's
depth.
