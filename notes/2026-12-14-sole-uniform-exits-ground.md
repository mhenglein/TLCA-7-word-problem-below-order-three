# First returns at stack indices

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [system](2026-12-14-sole-uniform-exits-system.md) · ordinary proof, part 2

Use the ground marks M_n,F_n of
part 1, with all unary rules active.
The weight in this pass is

    K(i,j)    max(i−1,j)
    U_{i,p}   i
    C_{p,j}   j
    S_p       0.

Only a marked rule can increase
weight above the larger of B and
its original weight. Indeed with
two positive stacks in a K rule
no nonleaf in A gives a stack.
A stack in a product must then
be an original leaf, or the outer
operator n_{i−1}. The same argument
works at a positive stack and a
nonstack in either order. The
remaining layers of U have smaller
stack indices and those of C use
only nonstacks after the first
layer. At n₀ and a nonstack all
new stacks are bounded by h, since
only zero on a stack can return a
stack. With two zeros the same
small bound suffices up to the
outer operator. S uses no stacks.

A large F can only be called by
a boundary name, since it requires
a positive stack on zero. We now
compute how far a call from a
boundary name can continue to M
without an intervening mark.

## 1. Scores

Give a direct call its own index
in the appropriate column if marked,
with no further continuation. For
an unmarked call use the following
score in the M column only. Ignore
S and all scores ≤B. A dash means
no output above B. Write XY for
presence of the syntactic bottom
x y anywhere in A, and likewise
for YX, XX, YY.

### If XY is absent

For K(i,j) with i≥2,j>0 take

    max(i−j, j−i+1).

All other unmarked calls have score
at most B.

In fact YX is present. In the two
positive stacks the only possible
direct K calls are the swap K(j,i−1)
and diagonals. The swap is present
and preserves the displayed number.
Two successive swaps decrease both
coordinates by one unless the first
has reached M. Repetition therefore
reaches exactly M of the displayed
index. A diagonal resets that
number to one. A call in a mixed
product can add large diagonals
only, since at most one assignment
is a stack and on a positive stack
and a nonstack all nonleaves are
nonstacks. The same remains true
in all subsequent mixed rules.
This proves the bound and attainment.

### If XY is present

Use the following tests, with W′
denoting any application tree including
a leaf.

    D_x    an occurrence of (x W′) x
    D_y    an occurrence of (y W′) x
    P_x    an occurrence of x (x W′).

For positive K(i,j), i≥2,j>0 take

    max(i−1,j)    if XX or YX or D_x or D_y,
    j             otherwise.

For C_{p,j} with j>0 take j if YY
and j−1 otherwise. For U_{i,p}
with i>0 take the first applicable
row.

| Condition | Score |
|---|---|
| XX | i |
| D_x or (YX and p>0) | i |
| YX and P_x | i−1 |
| Otherwise | — |

U with first index zero and C with
stack index zero have no high score.

## 2. Proof in the XY case

Every positive K(i,j) reaches M_j
by using XY repeatedly. In particular
a high diagonal can reach M at its
full index. At U with XX the first
layer contains K(i,i). At C with
YY the first layer contains K(j,j).
These facts already prove both
highest scores in those cases.

At C without YY, XX is present.
At a positive stack n_j as second
input there is no stack pair in
the first layer. The first y on
V₁ has a nonstack operand, since
V₁≠y and every nonleaf there is a
nonstack. It supplies U with first
index j−1. This suffices by XX.
Other high calls are either U
with first index j−1 or C on the
same stack, and all later layers
use nonstacks. Any path reaching
a large K must therefore have
dropped at least one.

Consider U without XX, so YY holds.
In the first layer let the first
input be n_i positive, the second
σ^p u. The only stack arguments
are literal x leaves. There is no
K directly in this layer.

* A C on n_i requires a prefixed
  operator before a literal x.
  This is either the leaf y at p>0
  or a product x W′, since only
  a stack operator can supply a
  prefix in a nonleaf here. These
  are exactly YX at positive p and
  D_x. Either gives the full score i
  by the C calculation.
* Otherwise one can use only U
  with first index i−1 in this layer.
  Later layers have smaller stack
  indices. If YX and P_x both hold,
  the latter supplies U_{i−1,1}
  when D_x is absent and p=0.
  It reaches index i−1 by YX for
  large i. If YX is absent as well
  as D_x, no U at any count can
  produce a high C. If YX holds
  but p=0 and P_x is absent too,
  the positive-stack U calls all
  have count zero, since an operand
  with a positive count would have
  to come from x W′. Later layers
  also have second count zero. This
  proves the last two rows.

At positive K(i,j), XX gives the
diagonal of index i−1. YX gives
K(j,i−1) reaching M_{i−1}, including
j=1 directly. If both are absent,
YY holds. Then either D_x or D_y
uses a prefixed operator before x
and gives C on n_{i−1}, again enough.
In the absence of all four tests,
the only direct K calls are from
XY and YY and preserve j. No C
on n_{i−1} is introduced via a
right leaf x. Indeed the only
possible nonleaf prefixed operators
are x W′ and y W′. All U calls
have no high score in this case,
including the outside stack action.
Thus j bounds all large returns.
This proves the table.

All the paths used for attainment
are actual projection paths. Literal
bottom calls survive by [part 1](2026-12-14-sole-uniform-exits-system.md#1-counts-products-and-rules).
Where a call is inside a unary
argument use its active left path.
No ground constant can conceal
a subterm, and any intermediate
K expanded in the calculation
has two positive stack inputs
and is unmarked.

## 3. Calculating the two rows

For M_n evaluate A at n₀,n_n.
For F_n evaluate at n_n,n₀ and
include the outside n_n product.
The former outside n₀ adds no call.
Read off all K,U,C calls of these
calculations using only the sorts
and counts, with the scores above.
No new such calls can be introduced
inside two-nonstack products. Do
not follow a call past a mark.
For each output column take the
maximum over scores above B,
subtracting n to obtain the offset.
If none exist enter −∞.

It suffices to do this at n=J₀.
For every n≥J₀ the high numerical
values are n_{n+e} with 0≤e≤h.
Indeed a nonleaf stack requires
a zero operator. All remaining
stacks have index at most h.
The special tests in the short
table are unchanged for large
indices. Nonstack counts are at
most 2h+5 by the short table
and the height allowance for
zero operators. Consecutive zero
operators raise an output by at
most h in total. On a large score
each formula therefore gives n
plus a fixed offset of absolute
value at most W. In the difference
test with two high indices the
result is small. Any discarded
score is bounded by B. These
facts prove the exact maximum
above B for all n≥J₀, including
absence if indicated. Below J₀
an opening at index n has weight
at most max(B,n+h), with no
further increase past this bound
before returning to the boundary.
