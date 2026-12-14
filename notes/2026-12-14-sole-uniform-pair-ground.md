# Removing a common long suffix in the ground pass

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-pair-prefix.md) · ordinary proof, part 3

Take I=M_t=K(1,t), t=m+a=f+c.
Both unlike bottoms are present.
The [ground scores](2026-12-14-sole-uniform-exits-ground.md)
apply. We compute enough of both
minimum languages to decide the
joint test. There can be paths
of quadratic length. The part
needing that many choices will
cancel.

## 1. A graph of literal calls

Start at P or Q and follow calls
toward I. Stop at I. Retain only
unmarked K,U,C calls of score t
and literal calls to I. Supply
each retained occurrence with
the [address to its stripped
result](2026-12-14-sole-uniform-address-paths.md#2-how-to-compute-the-sets)
in its layer. These are edges
with word labels. Use all the
occurrences, including nested ones.

Use the following evaluations and
extra edges or initial segments.

* At K(i,j) take A on n_{i−1},n_j
  and prepend L^{d(i−1)}. In
  addition, when i>1 and A has
  count p, include the outside
  U_{i−2,p} with empty address,
  subject to the same score test.
* At U_{i,p} take each layer on
  n_l for l=i down to 0, with
  second input at count p in
  the first and zero thereafter.
  Prepend L^{dl}. Layers with
  l<t cannot emit a score t at
  large t. Thus only l≥t matter.
* At C_{p,j} take the first layer
  on σ^{p−1}u,n_j with u inert,
  prepending R L^{d(p−1)}. All
  remaining layers use nonstacks.

The minimum direct addresses are
exactly the minimum concatenations
on paths in this graph. Indeed,
on a formal start no smaller active
boundary can be the source of I
without another P,Q. The same
holds for a low unmarked rule,
and a lower score before the
next boundary is insufficient
by definition. A score above t
on an unmarked path would violate
the maximum in the first column.
S does not generate ground names.
Thus a direct path to I has an
origin among the indicated calls.

To make this precise, follow the
actual projections with each new
literal tagged by the template
instance supplying it. The origin
of the final I and the successive
origins of its suppliers form a
chain of literal calls. If the
path leaves a template through
its actual argument, the supplying
origin is earlier. Cross such a
template to that argument by
its prescribed left path. This
is legal because every unary
name is active in this pass and
the left path only exposes J
until the argument. Any other
first entry into a copy uses an
extra R. For an explicit product
of two nonstacks the right operand
requires the initial R and the
rest may again use only L. These
are precisely the formal-parameter
replacements of [the address
proof](2026-12-14-sole-uniform-address-paths.md#3-exactness-of-the-list).
On a minimum path the replacements
therefore have the same words.
The K and U root edits correspond
to opening a unary at no cost.
Assignments to the two ceilings
are untouched along the resulting
route. Conversely any graph path
concatenates to a direct projection.
At a unary an independent call of
the template is followed without
entering the actual parameter, so
the changing parameters need no
state in this graph.

## 2. The shape at score t

Each K at score t, other than I,
has one of the forms

    K(v,t),     2≤v≤t,
    K(t+1,j),   1≤j≤t.

This uses YX in the positive-pair
score. Any U or C of this score
has stack index t or t+1 by the
same table. Its count is through
B. The initial boundary layers
have only low counts. In positive
layers no zero raises a count,
stack products give only small
counts and the other outputs
are rigid. A later U layer at
zero can give only small names.
Thus only a bounded number of
different mixed names occurs.

From a mixed name the only possible
K of this score is K(t,t). In
fact any large ground call there
comes from a diagonal on a single
positive stack. Positive K rules
emit only pairs on their two
stack inputs and mixed calls.
Consequently the following is
forced on a minimum graph path.

1. From K(v,t) use an x y occurrence
   to K(v−1,t). All other ways
   at this score would need to
   visit K(t,t), from y y or
   via mixed calls, and would
   revisit K(v,t) before I. The
   reverse pair and the x diagonal
   lose score. The compulsory
   outside left run at a positive
   K before a literal pair has
   positive length. A detour
   returning through mixed names
   also has positive cost since
   their high layers have a nonempty
   initial segment. Thus a revisit
   cannot be minimal.
2. From K(t+1,j) the pair exits at
   this score are K(j,t) and K(t,t)
   when supplied by the bottoms.
   Every mixed route to I again
   requires K(t,t). There is no
   new K of form K(t+1,j′) among
   any of these choices.

For the revisit assertion, once
at K(t,t) the first coordinate
can drop only one at a time via
x y until I, with every alternative
returning to K(t,t) or losing score.
This also proves the assertion
when v=t. Repetitions in the mixed
part are unnecessary by positive
cost, since t is large.

Thus one needs only boundedly many
paths up to the first K(v,t)
with 1≤v≤t. In the initial boundary
assignments each stack level is
through h or differs from the
high input by at most h. The
two high inputs m and f are each
within W of t. Therefore at this
first K(v,t) either v≤B or
v≥t−B. This includes arriving
by K(t+1,j) and by mixed names.
The sets of initial paths and all
these branches are stable for
large t. Indeed all necessary
stack labels here are small
constants or t plus a bounded
constant, and all prefix counts
are bounded. Each table test and
the choice at a short stack is
fixed eventually. Use only the
one or two high layers in U.
All addresses before this first
K have finitely many right choices
independent of t and affine left
runs.

## 3. Cancel the shared part

Increase the threshold so t>2B+2.
For v≤B finish the forced descent
to I. For v≥t−B finish only to
K(t−B,t). These are two finite
lists with affine left runs, by
the same bounded calculations.
Call the first list short and the
second long. Every long word still
needs the same suffix language S_t
of minimum paths from K(t−B,t)
to I. All choices of this suffix
are possible on every long route.

At each forced decrement the
minimum number of R is the same
integer ρ. Indeed the two inputs
are positive stacks. Every nonleaf
is a nonstack, and the distinction
between a stack and nonstack
operator determines the number
of right choices at each step.
So minimize on the x y positions
of just one such evaluation. Short
count exceptions can change only
a left run. The number of right
choices of a word of S_t is
ρ(t−B−1). Its left count is at
least

    d (t−B−1)(t−B)/2,

from the outside stack applications
at all the decrements.

For each source, minimize within
each nonempty list before deciding
between the lists. If both are
present, a positive ρ makes the
short list win eventually. For
ρ=0 first compare the right counts.
If equal the short list wins by
the quadratic lower bound. This
decides the winning list effectively
without computing the entire suffix
language. All thresholds here are
effective. To dominate any affine
bound by the displayed quadratic,
increase t until the difference
is positive with positive first
difference. Subsequent first
differences increase.

* If the two sources have different
  winning types, (2) in part 1
  fails eventually just by the
  left counts. One grows at least
  quadratically, the others in
  that equality are affine.
* If both are short use the finite
  lists directly. If both are long
  use the retained lists **without**
  S_t. Indeed the suffix adds the
  same cost to both minima. It
  also cancels on the right of
  a language equality such as
  (1), since S_t is nonempty and
  all its words have the same
  length. Remove exactly this
  length from every word on both
  sides. The converse follows by
  concatenation.

This proves an eventual joint
test even when the bottom pairs
send both sources through long
high diagonals. At each pass
use H₀ from [joint deletion](2026-12-14-sole-uniform-address-transport.md#4-joint-deletion)
increased to include the thresholds
of that pass. In the unary pass
use the r of [part 2](2026-12-14-sole-uniform-pair-unary.md).
Then the [finite support](2026-12-14-sole-uniform-exits-cut.md#5-finite-support)
argument applies as before.
