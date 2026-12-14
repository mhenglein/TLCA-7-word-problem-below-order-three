# Ground alignment from the cost

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [cost](2026-12-14-sole-uniform-final-y-cost.md) · ordinary proof, part 2

We prove the replacements for
parts 2–4 of [the two-bound
argument](2026-12-14-sole-uniform-spaced.md)
under the assumptions of part 1
here. Recall the measured indices
of that argument. Write

    q(k)=h(k+2),       J=(2ρ+3)(h+1).

The test for block k, k≥1,
looks for n_k by F followed
by at most q(k) choices of
which at most ρ are left.
Let e_k be as in part 1.

## 1. Before the first event

Use the plain and extended
expressions of [the run test](2026-12-14-sole-uniform-spaced-ground-read.md)
at fixed ordinary bound B.
As there, before the first
raw, Y or pure K on a symbolic
left walk, the successive
positions have symbolic
expressions at B, including
the path through K(i,h_c) up
to the raw at its endpoint.
This uses just the first two
products on a positive stack
and the literal U path.

At any such position the test
for k cannot succeed if

    k>B+J,    N>k+q(k)+3.                               (1)

Indeed each left choice outside
raw and Y increases the ordinary
bound by at most h+1. Each
**consecutive** right walk has
the same bound on increase,
including stripping as in part 1.
At a J descend literally. At
U,S,K,Z,Q follow the right paths
to the original argument or
stack, stopping if the path
ends earlier. All intermediate
lists are within a single
opening. A return to an argument
can be continued using its
original bound. This includes
mixed K and Q with a special
second index. The possible
overall increase before a raw
or Y is therefore through J.
At a raw or Y, even if active,
the remaining path cannot reach
a stack by part 1 §1. If inactive
there is no path from it to
a stack. A special stack has
index at least N. This proves
(1). On ordinary terms alone
we have also proved the bound
by the initial measured maximum,
enlarged to at least 2h+4, plus J.

## 2. Fixed terms

Given a finite set of ordinary
terms and a fixed displacement
bound, exclude their agreement
with long runs H_i or Y images,
at any of those displacements,
by the following finite test.
For a shift into the fixed
terms include their bounded
left derivatives using full
exposure. Missing rules can
only shorten the walks. Let D
bound the shifts into the long
blocks. Take C above 3h+10
and the measured indices in
the finite list. Choose k above

    C+2h+J+D+10.

There must be a test for k on
the long walk, starting at a
position in block k. Follow the
corresponding left walk from
the fixed term. We seek a start
H_i with i≥3 there, on any
operand.

Here are the details before
such a start. At J descend to
a subterm. At a unary name the
walk reaches the original rigid
parameter within d choices, with
intermediate bounds at most the
original bound enlarged to h+1.
At K(i,0) for i≤2 the new
indices are through h+2. At
K(i,j), i≤2 and j>0, take
di−1 choices to H_j on the
value of V₁. Until then the
indices are through max(i,j)+h+1.
At j≥3 this gives the required
start, including when H_j uses
a U₀. At j≤2 the value of V₁
uses only indices through h+2.
The resulting H_j expression
uses through 2h+5. For a stack
operand the latter assertion
uses just the indices of K.
For a nonstack it uses the U
or the single extra layer on
n₁ from the product formula.
Thus after this transition
we can use C again. No other
case increases the bound past
C except at the indicated
intermediate positions. At
any of these positions the
k test still fails by §1.

Consequently there is such a
start no later than the test
position. If the start is
inactive it cannot supply the
required choices. Otherwise
its second block, level 1,
is complete. The construction
in part 1 §2 displays n₁
there by the test for 1.
On the other side we are now
in a positive block. If this
is level 1 as well, use the
following precaution. Include
initial fixed derivatives to
a further 2d choices **before**
choosing C and k, and start
the argument there. The test
for k is still ahead. All
levels now tested against n₁
are above 1, a contradiction
by part 1 §2.

These tests require only finitely
many blocks. It suffices to
keep more than q(k)+q(1)+5
further layers through positions
d(k+4)+D. In particular no
bound on the time to encounter
a repeated ground name is needed.

## 3. Alignment and retention

For a proposed match at bounded
offset take k in (1) also beyond
the offset bound. The test
for k forces a first event on
the symbolic walk within d(k+1)
plus that displacement. A pure
K through B fails §2 with the
new displacement. For two runs
or Y starts use a fresh k′
above all these displacements.
In a run the last test for k′
within the complete blocks
under comparison is at

    dk′+e_{k′}.

In a Y it is d earlier. Require
both walks already in positive
blocks at the earlier position
and with more than q(k′) spare
layers through the later position.
Part 1 forces these positions
to coincide. Thus runs agree
in position. A Y cannot meet
a later Y or a run starting
at or after that Y. As in the
[earlier extension](2026-12-14-sole-uniform-rightmost-ground.md#3-starts-and-shifts),
this suffices for the first-event
and intermediate-range tests.
For the finite intermediate
range choose its lower edge
large enough for the test and
the exclusion against pure K
through B. The tests **against**
that range may subsequently
increase N.

For an intermediate G_j on
the N-layer nonstack walk use
the later run's test for any
fixed k>B+J+5 at dk+e_k.
If at least d(k+q(k)+5) steps
remain, the earlier run is
past its own last position with
that test and still has enough
spare layers. Otherwise apply
the bounded displacement test
at the plain endpoint with that
new displacement bound. This
works also for the shorter list
starting at layer one. E_j is
still excluded by the immediate
right observation as in [lowering
§1](2026-12-14-sole-uniform-spaced-ground-lower.md#1-intermediate-positions).

All remaining comparisons in
the lowering proof and [ground
retention](2026-12-14-sole-uniform-spaced-ground.md)
use unchanged literal projections,
paths and bounds. Hence the same
choice of ground ceiling works
after these finite increases in
the starting index.
