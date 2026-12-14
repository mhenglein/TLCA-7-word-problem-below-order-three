# Keeping two slots on the ground

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-two-route.md) · ordinary proof

Here P x y=x (y x V) with V any
**nonleaf** tree on x,y. We prove
the same uniform ground reduction
as in [the proof with at least three
slots](2026-12-14-sole-uniform-ground-pump.md).
The length in every formula is now
d=2. The missing observation below
is a real failure of the longer proof
as stated. We give the changes in
detail. No decoding theorem about
open words is needed.

## 1. The exceptional layer

Use the [two-square products and
positive restriction](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself).
These already cover two slots. In
particular take

    D₀=K(1,0),       n₁ · n₀=σ²D₀,

and open D₀ by exposing the J of
A*(n₀,V(n₀,n₀)). Use this even in
the ordinary part of a symbolic
product. The displayed D₀ is unrelated
to delay notation D(q,l,t,b). The
value of V on n₀,n₀ is not n₀ since
a product cannot give n₀. Thus the
opening is rigid, with the usual
bound 2h+2.

For the layer A*(u,v)=(v · u) · V*(u,v)
the following replaces blanket rigidity.

* If either input is a nonstack the
  result is rigid. Indeed the first
  product is then a nonstack and as
  operator gives a rigid term. This
  includes a zero operator adding a
  prefix to a nonstack. At two stacks
  with v positive the first product
  is again a nonstack, possibly with
  the exceptional double prefix.
* At u=n_t,v=n₀ the first product is
  n_{t+1}. Since V is a nonleaf, its
  value cannot be n₀. Thus this layer
  has exactly one prefix on a rigid
  term, by positive stack multiplication.
  The next outer layer on this input
  is rigid.

These assertions include the [symbolic
stack](2026-12-14-sole-uniform-lift.md#1-a-symbolic-stack)
with high h_c in place of a positive
stack. At u=h_c,v=n₀ the layer is
precisely σR_{c+1}(V*(h_c,n₀)).
In particular I(0,c,v) for c>0 is
a nonstack, rigid **except** at
c=1,v=n₀. There it is singly prefixed.
The general formulas for H,Q,Z,S,U
in the [delayed products](2026-12-14-sole-uniform-window.md#1-products-with-a-delayed-layer)
use only layers with a nonstack input,
so still hold. The K formula applies
to all K except D₀, using the possibly
prefixed inner layer. For example a
high operator against zero gives one
prefix on its K, and its K exposure
contains the extra inner prefix.

The ordinary bounds, the conditions
on mixed indices of [ground replacement
§1](2026-12-14-sole-uniform-ground-prune.md#1-the-two-sets)
and specialization of nonraw
exposures are unchanged. In the
exceptional high layer the new R
has operand V*(h_c,n₀). A low stack
there is a right comb with index ≤h.
Other numerical values there are high.
The single prefix itself adds no
indices. A following layer against
a nonstack preserves the same bounds.
The extra prefix in the small D₀
product likewise adds no indices and
D₀ uses only the small bound in its
opening. In all uses of the bound
on a pure K with maximum coordinate
u take max(2h+2,u+h+1). Thus B≥2h+2
and the larger B′ used for the middle
test still suffice. The unmarked
closure for T_i uses these same small
exceptions.

## 2. Shorter runs

Read stack observations on the right
while walking left, using the full
system for all necessary tests.
The positive blocks W_l, l>0, on
a rigid second input now have entries
star and l, since V is a nonleaf.
The zero block W₀ ends in 0. On a
prefixed second input the final
entry changes to a star.

At K(j,t) for t positive the first
j−1 blocks are complete. The term
after 2j−1 steps is K(t,j−1).
At j=t=1 the initial double prefix
still gives this same stripped
operator after one step. At H_j on
a nonstack the first j−1 blocks are
complete and block j−1 also is when
the input is rigid. At F_j=K(j,0),
j≥2, let v=V*(n_{j−1},n₀). By §1
the innermost layer is

    σT(j),       T(j)=K(j,t)  if v=n_t, t>0,
                      H_j(v)  otherwise.

There are **j−2** complete blocks,
then W_{j−2} with last entry a star.
Indeed the input there is σT(j) and
the first product is Q_{j−2}(T(j)).
The second start T(j) is reached
after 2j−2 choices. It has at least
j−1 complete blocks. Thus every
large K or H still starts a run,
with a compulsory zero at offset 1
and no zero from offset 2 through
at least 2(j−2)−1. The second start
of F is at the original formula
dj−2 and the lost last entry does
not affect alignment of two starts
at bounded distance.

Change the [fixed K test](2026-12-14-sole-uniform-turns.md#fixed-k)
as follows. Count a visit at every
K(j,t) with j≥3 or j=2,t>0. It gives
a zero at offset 1. Between visits
we have only F₁,F₂ and E_t. Each of
the two F has a fixed finite path to
the next constant, obtained by following
the left walk of its finite opening
and using the unary paths to parameters.
Each E_t reaches F_t in one step.
Thus the walk up to two visits or
repetition of a constant without such
a visit is effective. From a cycle
with a visit take two visits. The
second zero, or the bounded observations
on an ultimately periodic walk, still
exclude a sufficiently long run.
This also gives an effective test
for the first zero or its absence.
In particular we **never** require
a zero at offset 1 of F₂.

All bounded-delay and middle tests of
[stack lifting §3](2026-12-14-sole-uniform-lift.md#3-an-intermediate-range-that-cannot-be-crossed)
use fixed observations, bounded shifts
and unbounded run lengths. Use j−2
instead of j−1 as the general lower
bound on complete blocks, increasing
the large thresholds accordingly.
The walk before an actual raw or
ordinary K remains as there. At
K(l,h_c) it reaches R_c(n_{l−1})
in 2l−1 steps, with the same gap in
the observations. The two inputs at
that inner layer have positive second
stack. This proves the required
exclusions in this length too.

## 3. Distinguishing raw terms

Take N sufficiently large for §2 at
the bounds and finite shifts in [stack
lifting §4](2026-12-14-sole-uniform-lift.md#4-comparing-two-raw-terms).
The second starts for R₀ on a stack
are still

| Argument | Distance | Term |
|---|---|---|
| n₀ | 2N−2 | T(N) |
| n_l, l>0 | 2(N+l)−2 | K(N−1,l−1) |
| h_t | 2N−1 | K(N+t,N−1) |

The two positive cases follow by
one or two positive transitions of
§2. The unbounded high offsets in
the last line are distinguished by
the next gaps as before. Those runs
are at K with positive second stack
and have lost no block. At a difference
of one between the offsets align the
next starts, and at a larger difference
the earlier next zero is still within
the longer complete blocks.

Every other raw term, after opening
if needed, gives 2N choices to the
stripped part of the nonstack b
from §1, using b=v if c=0. This
residual is in plain symbolic syntax.
A match to a row requires alignment
from that residual with the second
start at displacement −2, 2l−2 or
−1 respectively. Hence only positive
l is possible, with K(N−1,l−1)
matching an actual raw term.

* For l≥3 at distance 2(N−1)−1 the
  K side gives K(l−1,N−2), with
  small or nonstack observation from
  its outer zero block. Every raw
  **except R₀(n₀)** supplies N−2
  there. At R₀(n₀) instead compare
  the following starts. From the K
  they occur at 2(N+l−2)−2 by the
  second row, and from F_N at 2N−2.
  The difference is 2(l−2)>0 and
  bounded, impossible by alignment.
* For l=1 the next gap is 2N−4 and
  for l=2 it is 2N−2. Against a
  nonstack b use the negative shift
  from its residual at 2N. Against
  the table only l=2 with the first
  row can agree. There K(N−2,0)
  would have to match T(N). From
  F_{N−2} the second start gives a
  compulsory zero at offset 2N−5.
  This lies inside the zero-free
  part of the **N−1** complete blocks
  of T(N), again impossible.

Thus R₀ on a stack can match only
the identical case. For two nonstack
ends b=σ^p u, b′=σ^{p′}u′ use the
remaining raw comparison of stack
lifting §4 without forcing p=0 at
c>0. Every layer in the N-layer
part is now on a nonstack. They
take 2N choices to the stripped
part. The last first product has
right child D(Φu,0,p,n_{N−1})
after exposure, with the same possible
Q survival at p=1. At p>0 this
child has H_{N−1} starting at 2p−1.
Two positive counts differing by
one would violate alignment there.
At a larger difference the earlier
compulsory zero lies in the initial
two-nonstack layers on the longer
side. At p=0 use the immediate positive
stack observation. Thus the counts
agree. The proper common subreduct of
the stripped parts or the alternative
of an identical surviving K follows
as before, also when U₀ survives
and the initial block is skipped.

## 4. Fixed ceiling and retention

Here is the remaining dependency check
for the [fixed ceiling lemma](2026-12-14-sole-uniform-lower.md)
and [rank induction](2026-12-14-sole-uniform-ground-pump.md).

* For two plain presentations at H
  the middle test and the raw alternatives
  are exactly §§2–3. At a raw decrease
  with a stack operand the first
  coordinate of the required opening
  stays above the positive stop a.
  Rebuilding the shifted delay on
  nonstack b uses its prefix count
  unchanged, including the count one
  at R₁(n₀). At the special D₀ rule
  the syntax is wholly ordinary.
* The mark exclusion in [ground
  replacement §2](2026-12-14-sole-uniform-ground-prune.md#2-through-the-first-n-layers)
  concerns only the full layers on
  a **nonstack** end. They have all
  first N−1 blocks. Use the fixed K
  and bounded shift tests of §2 above.
  A late E_j match can now have
  only q=1 choice left. Its required
  right child is A*(F_j,V*(n₀,n_j)),
  rigid. At p=0 the last right stack
  N−1 excludes it. At p>0 read the
  fixed symbolic right child with high
  floor j. The first zero test still
  bounds p. At an aligned raw start
  we have at least j−2 complete blocks,
  with j≥N+11. At p≥2 the observation
  at 2(N−1)−1 in H_{N−1} is a star
  against stack N−2. At p=1 there
  would be a new F_j start just
  2(N−1) choices after that H start.
  Its zero is within the longer
  zero-free segment. This proves
  mark exclusion at every proper
  intermediate position. The one-sided
  induction and its version with a
  literal J use no other rigidity.
  A marked F has c≥11 and hence its
  b is rigid.
* Use Y(b)=D(–,1,N,Φb) only for
  sufficiently large N, say N≥5.
  This term is rigid even on n₀,
  with at least the complete positive
  blocks 1 through N−3. The Y
  separation uses a fixed number
  of these after the ordinary bound
  is chosen. The smallness check at
  a stack end and the descent at
  any nonstack end still apply.
  The Q index test uses H_t(v) on
  rigid v with t complete blocks.
  The opposing plain raw has only
  N−2 guaranteed, so use the test for
  t≤N−3 and conclude t≤D or t≥N−2.
  Read the latter high indices at
  floor **N−2**, lowering to N−3 in
  the fixed-ceiling comparison on
  plain expressions. This requires
  just two extra units in choosing N.
  Use the same rule for f′ throughout,
  changing Q_t to Q_{t−1} at t≥N−2.
* In the proof on classes the only
  interior distance on a unary path
  of length two is one. At a proper
  raw position use Y as above. At
  a proper mark use the old comparison
  on its one-step descendant and the
  same U context. All new walking
  and template bounds remain fixed
  before N. The long raw descent
  still uses an arbitrary nonstack
  end with matching counts. At two
  F marks the competing second starts
  are 2j−2 and 2l−2, so align as
  before. A mixed pair of marks
  gives two starts one step apart.
  No right projection at a surviving
  name is needed.

These are the only changes to the
three rank steps. They again give
the effective ground ceiling from
an interval of 2(h+2)+1 edges. The
positive restriction is the one for
two slots, and the finite box includes
2h+2 for the special D₀ opening.
See [the unary application](2026-12-14-sole-uniform-two.md).
