# The cost of a right walk on prefixes

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-rightmost-ground.md) · ordinary proof, part 2

Keep the hypotheses of part 1.
Use the unary systems of the
[earlier theorem](2026-12-14-sole-uniform-spaced.md).
We specify the changes to
parts 5–10 of that proof. In
this note a number on its own
refers to a part of that theorem.
Only the lower bound on the
floor will increase.

## 1. Symbolic input

In [5](2026-12-14-sole-uniform-spaced-unary-system.md)
the one issue is retention of
special syntax in I. A product
with special syntax in the
operand retains it. In a delay
the last y retains the previous
operand in each layer. At
a zero on a special value the
offset increases. At a positive
stack acting on a special value
one gets W or a U containing
the remaining layers. A special
operator gives R. A designated
square gives T on a special
value, and otherwise S retains
its parameter. These facts
also follow by induction along
the products of 5. Thus the
specified slot retains special
syntax from its rightmost leaf.
In the application of that slot
it is the operand, so the result
retains it. Later spine products
retain special syntax from their
operator. Indeed such an operator
is special or is a nonstack
whose stripped rigid term still
contains special syntax. The
latter is kept as left argument
or parameter.

## 2. Counting walks

In [6 §1](2026-12-14-sole-uniform-spaced-unary-return.md#1-bounds)
allow a **nonempty consecutive
walk** of F in place of each
individual right choice. Require
all results except the last to
be rigid. This convention does
not allow passing through a
prefix. It suffices here.

For ordinary terms this costs at
most g regardless of length.
At a J descend to a subterm.
At K use the entire ground
opening and its right layers
down to a stack. Q and Z
likewise lead to a stack.
U and S lead to the parameter
through the original prefix.
Only at U₀ can one continue
on the rigid parameter. All
positions in a single opening
obey the original level bound.
At a collapsed extra ground name
use the ground bound and the
same argument at g. More
explicitly the W opening there
has final right child n₀ and
the collapsed raw is inert.
This proof applies also to the
two statements about arguments
of large counts. In particular
if all counts above j≥B are on
arguments in E_B, after one
such walk those above j+g are
still on arguments in E_B.
For the bound by proper subterms
use the same reasoning at j≥g.
Thus a left walk and a consecutive
right walk ending in count >3g
reach a proper subterm after
stripping. The jump and descent
arguments of 6 apply with these
longer observations, including
the use of threshold 4g.

For symbolic expressions bounded
by O_j the right walk has this
same cost until reaching a raw.
Indeed ordinary unary right paths
use the same templates with
ordinary stack constants. A W
opening ends at h_c. The left
walk estimate through a W is
unchanged.

## 3. Observing a delay

Take an action on s at level m.
To see σ^l s for 0≤l≤m−2 take

    F, then dl+d−t left steps, then r(l) rights,              (1)

where r(l) is obtained along
the right spine of V_t. Count
one for entering this slot and
one for each right edge in it.
Add l whenever that edge has
literal left child x. Thus

    1 ≤ r(l) ≤ 1+h(l+1).

Indeed the two inputs in that
layer are σ^l s and a rigid z.
Every nonleaf is rigid. A
nonleaf operator or y simply
attaches its operand, an x
operator puts l further layers
before that operand. All have
the final y. Only the final
right choice can observe a
positive prefix. This proof
also works for t=1, since the
first operator is z itself.

Replace the test of 6 §1 by (1)
throughout. In a comparison
against a symbolic expression
a raw image cannot occur **within
the final right walk** before
the last observation at k. From
a raw image the first N right
choices, if available, have
rigid results. But r(k)<N
need not hold with the original
bound on N. We therefore require

    N > 2+h(k+1)                                           (2)

as well. This is a finite
change to the floor only.
If a W occurs in that walk it
also cannot finish the test,
since its right child already
has count at least N. The
observations from a nonraw
expression are otherwise
literal specializations.

## 4. Disjointness and nonreturn

In 6 §2 use two right **walks**
for the observation on an action.
The exclusions by the absolute
bound now count walks. If a
high raw or W test starts during
a test at k, the combined number
of right walks is still at most
four, even if a right walk splits
at that point. On reaching any
pure term during the test the
remaining portion cannot give k
from E_B. The same argument
applies if that pure term is
the final right value itself.
All nonpure symbolic openings
preserve D_B. Thus at k the
symbolic side must have k
prefixes on a nonpure argument.

There is one change to the
proper subreduct argument there.
A designated square S_k(s) can
occur on the last right spine
in the tested layer. In fact
this can happen only at x x,
since the second input is rigid
and the other spine operators
give literal J. The extra
layers followed by F use
literal J at their roots.
If this S survives in the
common reduct, the symbolic
side has the same ordinary
name. Raw, W and pure syntax
have already been excluded.
Its parameter is nonpure
since k>B. We have the required
smaller common reduct of that
parameter image with s directly.
Otherwise take actual children
as before. This proves 6 §2,
also with M+g in place of M.

In 6 §3 the guarded choice π
uses the original single F.
Only its tests and the permitted
jumps need longer walks. A high
action still has a test at k
with two right walks, impossible
from E_B. An intervening raw
or W in the symbolic path uses
at most four right walks in the
argument controlling large
counts on E_B parameters.
The rest of the nonreturn and
mixed-path contradictions are
unchanged. In 6 §4 use (2)
to exclude a raw or W within
the final right walk. On the
preceding left walk there is
still the test at k+2 with
the same spare 2d choices.
The proof applies also to a
general action of level ≥k+4.

## 5. Comparing different parameters

In [7 §1](2026-12-14-sole-uniform-spaced-unary-read.md#1-two-opposing-jumps)
use (1) at k. On the left walk
the same two opposing jumps
arise from a proposed raw.
The right child at that position
must be rigid, hence reaches
s or the current layer's rigid
second input by at most h
left choices. The test at N−2
on the other side still starts
its final right walk later than
this. The observation at k+2
lies far enough ahead from the
left child r. Section 2 makes
both strict decreases valid.
A raw during the final right
walk is impossible by (2).
Thus the missing count k gives
the same contradiction against
O_{a+g}, also against O_{a+2g}.

In 7 §2 the two-choice observations
now mean F and a final right walk.
The count bounds and the position
before the last walk use exactly
the same estimates, with d−t
in place of d−2 in the positions.
In §3 a raw on the symbolic
path in the last walk of the
test at k is excluded by (2).
In §4 the level of U is still
read by a single F, and Z still
shows its final zero after the
same number of consecutive
rights. In §5 use the new jump
at j−2 after d(j−2)+d−t left
steps. The positions leading to
r or to the stripped operand
occur before d(j−2) as before.
This completes the check of 7.

## 6. Lowering

[8](2026-12-14-sole-uniform-spaced-unary-transfer.md)
uses the actual final y and
the just established separation
and presentation lemmas. In
[9](2026-12-14-sole-uniform-spaced-unary-lower.md)
the dN left walks still use only
the original first product. The
possible S at V₁=y is already
allowed there. These proofs and
[10](2026-12-14-sole-uniform-spaced-unary.md)
therefore apply unchanged on
enlarging the lower bound for
N. Require (2) at every floor
used, including k=20G. For
example replace the bound
200G by

    200G + 10 + h(20G+1).

This suffices even at N−8g−1.
Nothing changes in the widths
of the two intervals or the
number of questions.
