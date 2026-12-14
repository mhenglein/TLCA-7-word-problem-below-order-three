# Nested records and the spacing between large operators

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](2026-12-14-sole-uniform-spacing-route.md) · ordinary proof for review

Consider the [simultaneous tie](2026-12-14-sole-uniform-both.md#6-the-decision-and-the-missing-case)

    P x y=x (y x V₂ … V_d),     d≥3,
    R>0,      A₀=C+G−R>0.

This gives a uniform decision including divergent
inputs under the syntax and spacing tests of §1.
Unlike [the direct case](2026-12-14-sole-uniform-direct.md)
one or both maximum records may be nested inside
other applications. The positions e,f below range
from 2 through d. We use the [last-argument
extension](2026-12-14-sole-uniform-direct-last.md)
and the [right-turn lemma](2026-12-14-sole-uniform-inherit.md).

## 1. A finite test on the letter

Write j=i+R−C. Use the following selections.

* If C>0 select a subtree (x^C y) x of some V_e
  for the E row. If C=0 use the initial y x,
  with no further E test.
* Select a subtree (y^{R+1} x) y of some V_f
  for the F row.

At each proper ancestor within the selected V,
from its root down towards that occurrence,
assign the following entry. The power
notation denotes a right comb, including t=0.
The zero variable a and high variable b are x,y
at E and y,x at F. Let n=j at E and n=i−1
at F.

| Where is the selection? | Other branch | Entry |
|---|---|---|
| In the operator | any | 1 |
| In the operand | a^t a on left | dt |
| In the operand | a^t b on left | a large block of length dN, N=n+t |

A selection with any other step fails this test.
Call an entry in the last row a large operator.
All other entries have bounded length independent
of i. Read these lists from outside to inside.

For each large operator let g be the sum of
the bounded entries after it up to the next
large operator or the end of this list. Require

    dN+g ≠ di−2     at E,
    dN+g ≠ dj−2     at F.

The i terms cancel, so these tests do not require
a choice of i. At C=0 also require f≥4 and a
total F list length <d−1. Thus at C=0 this list
has no large operator. Accept a letter for this
theorem if there is a passing choice for both rows.

For example take the four-unit list of the
[previous proof](2026-12-14-sole-uniform-both.md#6-the-decision-and-the-missing-case).
Put its second tree (x y) x under an application
of y, and put its fourth tree (y (y x)) y under
an application of x. At E the changed second
tree applies n_j to the selected nonstack.
At F the changed fourth applies n_{i−1}.
Neither outer application gives a numerical
record in either assignment. Both lists have
one large block with g=0, passing since d≥3.
One can iterate these two changes, with the
same result.

## 2. Ground paths

Use the two assignments and ceiling descent of
[the direct proof](2026-12-14-sole-uniform-direct.md#1-simultaneous-assignment).
Both paths are to F_{i+R}. The terminal value
of each selected numerical record is exactly
σF_{i+R}. On entering any nonstack strip
prefixes when necessary. Throughout a selected
V follow the ordinary left walk, as follows.

* An enclosing operator containing the selection
  gives its stripped value in one exposed left
  step, regardless of the operand.
* A left n_t on the branch gives its stripped
  operand after dt left steps. For t=0 only a
  prefix changes. For a high N the walk through
  H_N consists of W₀ through W_{N−1}, with
  the last observation allowed to change to
  a star.

Use L for a left choice and Rt for right.
The following describes the entrance before
the list. In the column headed extra, take a
further left walk of the specified length after
the indicated choices. Disregard prefix stripping
in the lengths. The initial case C=0 at E needs
no list and ends at F_j=F_{i+R}.

| Row | Choices | Extra |
|---|---|---|
| E, C=0 | L^{d−1} | 0 |
| E, e≥3 | L^{d−e} Rt | 0 |
| E, e=2 | L^{d−2} Rt | d |
| F, f≥4 | L^{di−f} Rt | 0 |
| F, f=3 | L^{di−3} Rt | d |
| F, f=2 | L^{di−2} | di |

Indeed for e=2 or f=3 the operator is a singly
prefixed rigid value. On the nonstack holding
the selection, taking its right child exposes
one layer of the two-nonstack formula, with d
choices to the stripped operand. At f=2 the
operator n_i gives σ H_i on the selected
nonstack. At di−2 we are at H_i, thus the
extra di choices form a large block. All
other entrances were checked in the direct
case. Except for the endpoints, these paths
have no assigned root. The long left walks
enter only the designated branch and never
open a K on the way.

### Size convention and alignment

Write h for maximum V height as before. For
definiteness put

    B=100(d+1)(h+d+|G|+C+R+A₀+10)^3.

Take i after the previous baseline so large
that i,j>20B. The bounded entries of any
list sum to at most h(1+dh). Each large
N differs from i or j by at most h+1+C+R.
Thus d, all initial bounded additions, all
g, and differences of the form
|dN+g−(dq−2)| for q=i,j are each <B.
The same estimates hold with N=i+R and
g=0.

We call W₀ through W_{N−1} a long run when
N is large as here. The proof uses only
that the observation at offset d−1 is zero
and none from d to dN−1 is zero, also when
the last observation is a star. Include the
first and second runs of F_t of length d(t−1)
for the large t in use. On matching sequences,
two run starts at distance at most 4B must
coincide. Otherwise the later mandatory zero
contradicts the earlier run.

After an entrance with Rt the remaining walk
is a bounded initial part followed by the large
blocks of the list with the gaps just specified,
then the terminal F_{i+R}. At f=2 start instead
at H_i with its extra block, followed by the
same list description. Call the starts of all
these blocks and the terminal **starts**. At
a proposed match to F_q, q=i or j, on this
part or up to d steps beyond the terminal, a
start is required at that exact position.
Indeed in a bounded gap or near either end
of a block use the run comparison just given.
Deep in a block, with more than 2B steps from
both ends, the compulsory zero fails directly.
For the first or last bounded gap there is
always a following start, including the terminal.

At a large operator of the list such a match
also requires its next start to be at distance
dq−2. Indeed the second F_q run begins at that
distance while the next start lies at dN+g.
They are within B, forcing coincidence. This
is precisely the equality excluded by §1.

### Excluding the other source

At E, before taking Rt, a match to F_i
would put its first run at positive distance
≤d−1 from that of F_j on the E left walk.
This also handles the initial E walk before
the endpoint at C=0.
After Rt a match before the end is impossible
by the spacing test with q=i.

At F, consider first the positions up to
the right turn or up to arrival at H_i.
A match to E_j at offset u would start
F_j at v=u+d−1, with

    d−1 ≤ v ≤ di−2+d−1.

As in §2 of the direct proof, either the
zero test in the first run fails, or v lies
within 4d of di−2 and must equal it. This
would match i−2 with the first entry of
E_j. It is possible only for V_d=x^t y
with j+t=i−2. But then the next zero in
the second F_j run contradicts alignment
as in the [last-argument proof](2026-12-14-sole-uniform-direct-last.md#ground-case).
This includes H_i itself when f=2. The use
of i−2 is valid because d≥3.

At a later position, a match to E_j would
give a match to F_j exactly d−1 left steps
further on. This point could be as much as
d−2 steps beyond the terminal. The start
test still applies. The point is past the
initial H_i start if there was one. A list
start contradicts the spacing test with q=j.
Coincidence with the terminal F_{i+R} is
impossible at C>0 since i+R=j+C. The two
second runs would start dC apart, positive
and <B. At C=0 the F suffix after the right
turn has length <d−1, so coincidence with
the terminal is impossible too.

This proves ground separation. The first
finite restriction follows as in the
two-square proof. Use it for the next part.

## 3. The unary paths

Use the same template choices now starting
at U_j(r) and Z_{i−1}(r), aiming at

    Z_{i+R−1}(r).

In addition to the preceding bounds, take i
large enough for [parameter identification](2026-12-14-sole-uniform-inherit.md#3-along-a-selected-path)
and for i,j and every N to exceed P+10, with
P calculated from the retained ground rules
as in [§3 of the direct proof](2026-12-14-sole-uniform-direct.md#3-two-bounded-observations-after-the-ground-cut).
Increasing i by a further fixed amount never
changes the tests. The path to the target
and all its rigid suffixes meet the hypotheses
of the right-turn lemma. At any proper rigid
intermediate position T,

* a current match to U_j or Z_{i−1} is on an
  argument equal to r in the ceiling congruence,
* T cannot equal r in that congruence.

The second assertion also holds at the terminal,
using the path with zero steps and later separation.
The applications use the **next** stage for both
members of each comparison. In particular a return
to the starting symbol can be treated by transitivity,
exactly as for the ground constants. We only need
to exclude the other symbol.

### Entrances

At U_j take d−e left choices and a right choice
to the selected V, including e=2. At C=0 take
d−1 left choices to the endpoint instead.
Before this right turn or endpoint a match
to Z_{i−1} is impossible by the bounded right
arguments of the U spine in §4 of the direct
proof. The same argument works at the initial
U root. Strip prefixes on entering the list.

At Z_{i−1} go right, through the d(i−1) left
choices to c_{i−1}, then d−f more left choices.
At f≥3 turn right to the selected V. At f=2
we are instead at the second product

    (σ^i r) · v,      v=V₂(σ^{i−1}r,n₀),

with v a nonstack. Treat it as an additional
large operator with N=i before the F list.

From the first right turn through these
entrance positions, write l for the left
length to r. At l>d a U_j match would
force Z_{j−1} after d−1 choices, at a
position with at least two steps left to
r. Such positions are excluded by the
right length tests of §4 of the direct
proof. At l=d use [the length-d exclusion](2026-12-14-sole-uniform-direct-last.md#unary-case)
and the corresponding case in that proof
for V_d not of the form x^t y. At l<d a
match to U_j(r) would give after l steps

    r ≈ L^l U_j(r).

This is a periodic left trajectory passing
through Z_{j−1}(r), impossible by §3 of
the direct proof. This last test uses the
recovered parameter, and includes l=1 in
the case f=2.

### Suffixes

The bounded list entries give exactly the
same numbers of left choices as on the ground
path, ignoring initial prefixes. A large
operator gives a different form now. If v
is the nonstack on the selected branch after
it, the product is

    (σ^N r) · v = J(r,h₀),
    h_N=v,    h_k=A*(σ^k r,h_{k+1})   for k<N.

Here we include the additional operator at
f=2. The walk goes right, then dN left to
stripped v. In h₀ the observed prefix count
at offset d(N−2)+d−1 is N−2. The operator
at that first product is rigid even if v
was prefixed. Thus the right child exhibits
a count >P at distance >2B.

Call the displayed J and the terminal the
**large positions**. From any other rigid
point of a suffix the path to its next
large position is entirely left. At a large
operator the walk from the right child to
the next large position consists of

    D₁=dN+g

left choices. The initial operator at f=2
has its own such length but will not need a
spacing test.

## 4. Matching a Z on the suffix

Fix q=i or j, using the length test only
when q≤i. A match at a rigid suffix
position to Z_{q−1}(r) is impossible if the
position is not large. Taking one left step
would make r equal to the next point on
the path, excluded by §3.

Suppose a large operator of the list matches
Z_{q−1}(r). Its right child h₀ must match
the right child of Z_{q−1}(r), of length
λ=dq−1 to r. We show that D₁=λ−1 is
necessary.

* If D₁≥λ, projecting λ times makes r
  equal to a position on the chosen path
  up to and including the next large
  position. Apply the same no-return test.
* If D₁<λ−1, after D₁ left choices the
  next large position would match a point
  of remaining length l=λ−D₁≥2 on the
  right side of Z_{q−1}. All such points
  are literal J roots. A later terminal
  cannot match one by higher separation.
  For that use of separation both terms are
  in T_{i+1}, since the Z rule is earlier or current
  and this left walk visits only J roots.
* It remains in the second case to exclude
  another large operator, with its left
  child equal to r. If l>d, one more left
  choice forces r to equal a residual
  returning to r in l−1≥d choices, including
  the high count q−2 at distance d from r.
  This violates periodicity. If l=d, the
  immediate right count at that point of
  the Z walk is q−2>0 whereas the large
  operator has a rigid right child.
* Finally at 2≤l<d the right argument is
  one of V₃,…,V_d evaluated at σ^{q−1}r,n₀.
  If rigid it leads to ground K or r in
  ≤h(1+dh)<B left choices as in §4 of
  the direct proof. A stack or a positive
  prefix fails immediately. A ground K
  contradicts the high right-child observation
  of the large operator after >2B steps.
  To project to r in the ceiling system,
  first exclude any intervening later
  label. At a first such point both sides
  are in T_{i+1}. The other walk has only
  J roots through its first B steps, so
  higher separation rules that out.
  Arrival at r in these first B steps
  contradicts no-return. Indeed the large
  operator leads through its next dN left
  choices after turning right, with dN>B
  for its own N, so one is still on the
  chosen path.

Thus the only possibility at a large operator
of the list is D₁=dq−2. For the E path take
q=i to exclude every intermediate Z_{i−1}
match. For the F path, a match to U_j(r)
requires a Z_{j−1}(r) match after d−1 left
choices. If a large position were reached
sooner, its left child r would occur before
d choices. Taking the corresponding choices
in U_j(r) contradicts the same periodicity
argument as at l<d in §3. Here the comparison
uses full unary equality after the ground
cut when taking the left child of a later
terminal. If no large position occurs sooner,
the Z test with q=j excludes the match at
an ordinary point or a large operator by
the F spacing condition. The extra initial
operator at f=2 cannot be the destination of
these d−1 steps, since it precedes the suffix
and has already been treated.

There is one stage convention in this test.
When j>i the comparison with Z_{j−1}
is already with a **later** root. Its
argument r is in the original set and the
U opening fits T_{i+1}. Higher separation
excludes a match before the terminal
without opening Z_{j−1}. In applying the
length calculation above for q≤i the
Z rule is active, earlier or current, so
its opening does stay within T_{i+1}.

If the d−1 choices end at the terminal,
a match to Z_{j−1} requires j=i+R by
higher separation there, hence C=0. But
at C=0 the entire F suffix after turning
right at V_f has fewer than d−1 choices.
This finishes the exclusions.

We have the simultaneous criterion of the
direct proof with its return provision extended
to equal unary parameters. Apply the two
deletions and the finite decision as there.
The tests are sufficient only. For instance,
a right turn behind an operator evaluating
to a nonstack is outside the syntax test.
The equality dN+g=dq−2 does not establish
an actual match. Can one still distinguish
the sources using the children in the
intervening bounded part? The [one-letter
problem](../research/questions/Q005.md)
remains open.
