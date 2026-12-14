# Testing the two children along a suffix

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-sibling-distance.md) · ordinary proof, part 2

Decorate every choice of every
minimum direct word to D from
the two top symbols with the
following observations of the
exposure just before the choice.

* Give the shape of the right
  child, namely stack with its
  index or nonstack with its
  count. The left child is rigid.
* Give the two truncated costs
  min(δ,c(left)) and min(δ,c(right))
  from part 1.

The observations refer to the
actual two children, before stripping
for the next choice. The formal
opening on the inert argument
suffices. A direct route from a
high symbol has the same child
shapes and costs for any old
argument, by part 1 §1.

## 1. The test

Apply the [single-target comparison](2026-12-14-sole-uniform-address-transport.md#3-a-necessary-factorization)
with these decorations on all words.
At equal minimum costs require a
difference of the decorated sets
for success. At unequal costs use
the more expensive set on the left.
Reject the possibility of matching
if any of its words has no cheaper
suffix with identical decorations
throughout the suffix. More fully,
one can require a cover by whole
translated sets as in that proof.
Here a whole translate uses the
same prefix including decorations
and every word in the cheaper
decorated set.

To justify necessity, use the
old competing term in that argument.
At the last hit its parameter is
old. From the hit along each of the
cheaper words, compare the children
with those on the original side.
Both have the same observations
by congruence, projections and
part 1 (1). The original word
and every replacement from the
one-target proof are direct there.
The part up to the hit uses a
fixed prefix of the original
word, so retains its decorations.
This gives the claimed whole
translate. The equal-cost case
uses both directions at the root.
No property of the competing term
before the hit is needed beyond the
original transport argument.

Consequently on success one may
delete both rules as before. The
additional test needs only the
second column. It can also be used
after failure to separate by both
columns.

## 2. Computing decorations

Use the finite list of syntactic
origins and [their prescribed words](2026-12-14-sole-uniform-address-paths.md#2-how-to-compute-the-sets).
Evaluate the shape and cost at
each node by part 1 §2. Stop a
selected route at its origin.
Always follow the stripped value
at each ancestor. These are the
observations for each piece of
the word.

* Going left at a nonstack operator
  or taking the initial R to the
  operand, use the two children in
  part 1 §3. At p=0 simply take
  the operand as right child.
* Going to a nonstack operand from
  a stack n_j, traverse j layers
  along their left spines. At zero
  just strip. Going to such an
  operand after the initial R at
  a nonstack operator of count p,
  traverse p layers similarly.
* At ground P there is no extra
  piece. At ground Q use the
  outside f stack layers. At unary
  P there is no extra piece. At
  unary Q take the initial R
  with left cost ∞. The right
  child is rigid at large f with
  cost df L plus that on the
  selected A result. Traverse its
  f outer layers.

Here is the explicit calculation
during any run of j layers. Let v
be the input of the innermost
layer and V its cost. It is a
nonstack. In the unary Q case
it is A*(σ^f u,n₀) with the new
D occurrences. On the run all
left choices are on a minimum
route to one of the copies in v.
Number the layers from 0 on the
outside through j−1. At layer l
the first input is n_l or σ^l u
respectively, in the latter case
with the stripped operator of the
product as u. The second input
has the following data.

    l=j−1      shape of v, cost V
    l<j−1      rigid, cost V + d(j−1−l)L.

Indeed all earlier layer results
in order of application are rigid.
The indicated cost is achieved
by following the left choices to
v. A cheaper inherited route from
one of these positions would
contradict minimality. To see this
even if a parameter path passed
another assigned root, take the
first entry to the selected origin
in the contributing literal syntax.
On these layers a high enclosing
unary in the unary pass could
only act on the bare original
parameter, which has infinite
cost. In the ground pass the high
symbols are constants. Hence no
P,Q can enclose a finite-cost
copy on these inherited paths.
Likewise a cheaper choice within
v than the selected one would
shorten the word. Equivalently,
on a nonstack delay the initial
operator cannot supply a cheaper
copy anywhere in the layers since
it was already available by L.

Evaluate one layer of A at these
data. For its d choices take the
right products on the left spine
in reverse slot order, meaning
the application at slot d first.
Every operator there is a nonstack.
Use part 1 §3 on each application
to obtain the two children.
A designated square on that spine
has precisely the same exposed
children as the ordinary product.
At each step the stripped operator
is the next left child. This
computes every observation without
expanding the j layers together.

## 3. Uniformity

The number of syntactic candidate
words is finite independent of H.
Their lengths are affine in H for
large H, and which are minimum is
already fixed at an effective
threshold. Each is a concatenation
of a fixed number of individual
choices and runs as in §2. The
decorations inside a run, with
one of d positions fixed, are
piecewise affine in H and l.
All conditions on the pieces are
linear integer comparisons.

Indeed the initial shapes follow
the short table and the test of
a new D is an equality of indices.
All the additions in the cost
table have affine left counts
and constant right counts on a
piece. A stack or prefix count
is multiplied only by the fixed
d. The operation of taking a
minimum compares the first counts
and then the second ones. This
applies also to the inner evaluation
in part 1 §3. Infinity is a separate
case and truncation uses an eventual
affine choice for δ. There is no
iteration with a variable number
of piecewise operations.

To test equality on two specified
segments with affine end positions,
ask whether some pair of aligned
positions differs. For clarity,
a run position measured from a
segment start has the form

    a H + b + d l

at a fixed slot. A single choice
uses the same expression with
l restricted to zero. Segment
membership and the range of l
give linear constraints. Enumerate
two pieces of the two decorations
and an inequality in any one
field, including the direction.
After splitting the finitely many
residues of H modulo d, aligning
the positions either fails or
determines the second variable l′
as the first l plus an affine
integer in the quotient.

This leaves finitely many systems
of linear inequalities on l with
right sides affine in one variable.
For each system take integer upper
and lower bounds by division,
also testing the inequalities with
zero coefficient of l. Split the
quotient again by the product of
the nonzero absolute coefficients
to remove the floors and ceilings.
The upper and lower bounds now
compare by affine signs for all
large arguments. Thus on each
of a computable finite number of
residue classes all segment tests
are settled from an effective
threshold on.

Use this for suffix comparisons
and also for equality of translated
prefixes. The lengths of all
minimum words in each set agree.
Hence the cut for the putative
prefix is at a known affine
length, and only prefixes of the
listed words need be tried. Test
the finite cover on each residue
class. If the obstruction to a
match holds on every class then
joint deletion applies at every
sufficiently large H. Increase
[the original cutoff](2026-12-14-sole-uniform-address-transport.md#4-joint-deletion)
to at least the common threshold
and use r of part 1 there. If
a class remains, draw no conclusion
from this test alone.
