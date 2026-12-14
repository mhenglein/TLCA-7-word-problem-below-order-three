# First returns at prefix counts

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [system](2026-12-14-sole-uniform-exits-system.md) · ordinary proof, part 3

Hold the ground restriction fixed,
including a finite bound on stack
indices used in K,U,C rules, as
specified in [part 4](2026-12-14-sole-uniform-exits-cut.md).
Keep the unmarked unary rules at
all prefix counts on these stacks.
Mark R_n=U_{0,n} and Z_n=C_{n+1,0}
for n≥1.

We first use the unedited definitions.
K and all names in its templates
have bounded prefix indices. In
fact these are at most B. At the
stack assignments of a K rule the
only initial prefixes are the small
ones prescribed by the table. A
further zero can raise such a count
at most h times. Two nonstack
inputs contribute only S through
the maximum of their counts. Root
edits required in part 1 may use
a few small indices as well. They
do not affect the high paths below.

## 1. Through a positive stack

As in [part 2](2026-12-14-sole-uniform-exits-ground.md),
use XY and YX for the two unlike
bottom tests. Only U_{i,p} and
C_{p,j} with i,j positive can be
intermediate sources of large
returns. S never reaches a boundary.
The large return from either of
these mixed names is always to R.
Use the following table for the
largest such output, discarding
indices ≤B.

| Call | If XY and YX | If XY only | If YX only |
|---|---|---|---|
| U_{i,p} | p | p | p−i |
| C_{p,j} | p−1 | — | p−j |

Here p may be zero for U. A dash
means no large output. An index
below the table threshold cannot
be increased to one above it by
an unmarked call path.

Indeed in U only the first layer
on n_i,σ^p u sees the count p.
Every nonleaf is a nonstack, with
count at most two, including the
one-slot square n₁ · n₁. To make a new
mixed call with a large count,
an operand of a literal positive
stack must be the prefixed leaf,
or the converse. Thus the only
large mixed calls are

    XY     U_{i−1,p}(u)
    YX     C_{p,i}(u).

In C the first layer is at
σ^{p−1} u,n_j. Likewise the only
possible large calls are

    XY     C_{p−1,j}(u)
    YX     U_{j−1,p−1}(u).

The layer result is a nonstack,
so all later layers use two nonstacks.
The high calls occur whenever the
corresponding bottom is present
at the indicated large counts.
If XY holds, repeated use in U
takes p to R_p without decreasing
p. From C one first needs YX to
move to U, losing at least one.
If only YX holds, the two transitions
alternate and the count decreases
by one at each C. This gives exactly
the last column. No such call can
have a large Z destination since
the stack assignment is positive,
or in the later layers of U at zero
the second input has count zero.
At those low inputs a zero can only
create a bounded count in the tree.

## 2. Computing first returns from the boundary

For R_n evaluate A* at n₀,σ^n u,
and for Z_n at σ^n u,n₀ on a fresh
inert parameter. Use the actual
U and C name indices in the named
products. On reaching a marked
name give its own index to its
own column. For every other U or C
call use the R score in §1. All
other high unary names are S and
contribute nothing. For Z the
computed A is a nonstack, so the
remaining layers in C contain
no mixed calls.

Compute each maximum above B as
in the ground calculation, at n=J₀.
Return the offset from n or −∞.
Indeed every high count comes from
the high leaf followed by some
number of zero operators. Such a
value is σ^{n+e} u, 0≤e≤h. All
stacks here are through h and
the sorts and small counts are
independent of n≥J₀. Every mixed
call is either bounded or has count
n+e **on u itself**. The positive
stack in the table is then at
most h. Thus every reported offset
has absolute value at most W and
is exact for all n≥J₀. At n<J₀
the absolute output indices until
the first return are bounded by
max(B,n+h), by the same zero and
height bounds.

## 3. Why the maximum is visible

Take a maximizing large call,
continuing by §1 where necessary.
Every step to such a call preserves
the same formal argument u. In
particular the high count in any
intermediate mixed call is still
above B when its output is above B.

No literal occurrence needed here
can be hidden inside an inactive
unary call. Such an enclosing name
would have to be R or Z with a
large index. Its own argument is
the **bare** u by the same count
test, so cannot contain the selected
call. This reasoning applies to
each template used, and the call
chosen for the next layer is again
on u. Through any other unary name
on the route take the fixed left
path of [part 1](2026-12-14-sole-uniform-exits-system.md#2-exposure).
At a J choose the child containing
the call and strip a positive
prefix if necessary. The occurrences
survive even when their value is
used as a prefixed argument, by
the literal retention in part 1.

Consequently a path to each indicated
maximum exists on a formal parameter
using the assigned activation,
the unmarked rules and paths through
active low boundary names. For
example, at A=y ((x x) ((x x) (x y)))
the inner value at R_n includes
R₁(R_{n+1}(u)). One passes through
R₁ to reach its argument. This
is a projection route to a nested
literal included in a single call
of the numerical graph. It reaches
the actual name on that parameter.
The same applies to a concatenation
of such paths through specified
active boundary names. This holds
before substituting **any** particular
rigid value, a point used in
[the cut](2026-12-14-sole-uniform-exits-cut.md).
