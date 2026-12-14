# An earlier x and a final y suffice

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-spaced-route.md) · [review](../reviews/sole-uniform-spaced.md) · ordinary theorem

**Theorem.** For

    P x y = x (y V₁ … V_d),    V_d=y,    V_t=x for some 1≤t<d,

with all other slots arbitrary
application trees on x,y, there
is a uniform decision for βη
conversion of two finite nonempty
application trees on P. Both
inputs may diverge. There is
no condition on either table of
[first returns](2026-12-14-sole-uniform-exits.md)
and no advice depending on P.

## Algorithm

Use the first such t. At t=1
use [the initial-slot result](2026-12-14-sole-uniform-two.md).
For d≤3 the remaining cases have
a [mixed suffix of leaves](2026-12-14-sole-uniform-leading.md).
Take d≥4, t≥2. The linked proofs
first take t=2. The changes for
larger t are below.

1. Evaluate the two words by
   [part 1](2026-12-14-sole-uniform-spaced-products.md)
   on the zero stack. This is
   exact by the product identities
   and [C121](../research/claims/C121.md).
   Write h for the height of
   y V₁ … V_d.
2. Use [the ground bound](2026-12-14-sole-uniform-spaced-ground.md#4-retention-and-cutoff)
   H₀. Keep E_j and G_j through
   H₀ and all other ground rules.
   Restrict stack, K and Q indices
   to b=H₀+h+1. The forward
   bound in part 1 and common
   reducts justify discarding all
   larger indices. The only unary
   edit so far inlines an active
   Q or S in a U body. Undo it.
3. From these ground data compute
   g,w by [part 5](2026-12-14-sole-uniform-spaced-unary-system.md#2-two-kinds-of-bounds),
   then G,δ by [part 9](2026-12-14-sole-uniform-spaced-unary-lower.md).
   Let i₀ bound the U,Z indices in
   the inputs and 200G+δ+1. Keep
   U,Z exactly through H₁=i₀+2w+1
   by [part 10](2026-12-14-sole-uniform-spaced-unary.md#4-retention).
   Here Z₁ and Q₀ are one name,
   always active. All other Q
   and all S stay active.
4. Restore the U edit. Take the
   largest S index in the inputs
   and the finite active K,Q,U,Z
   bodies, or zero if absent. Keep
   S through that bound. Its
   two-nonstack opening introduces
   no U,Z or larger S by part 5.
   Keep also all the free names
   actually used, with no rule.
   This finite support is closed
   on the inputs by the same
   product bounds. Run [the finite
   comparison](2026-12-14-sole-uniform-spines.md).
   The edited U has a literal
   left path to its argument.
   Every other active unary has
   that argument as left child.

This proves the stated decision.
Only the ordinary systems occur
in the algorithm.

## How the two bounds work

At each fixed ceiling H look
at the two kinds of names near
a moving index i. Ask for which
kind and offset the name has an
equal explicit application J
within the i bound. Lowering
the level preserves each success.
There are at most 2w questions.
An interval of 2w+1 steps
contains an unchanged pair.
Using this pair one can lower
**any** proof of the input
comparison at H+1 to H. Every
proof fits a finite ceiling, so
the bottom of this descent is
effective without answering the
questions. The two w's differ.

* For ground terms the entire
  operand is recovered by the
  last slot. A long stack displays
  an increasing sequence of stack
  observations. [Part 2](2026-12-14-sole-uniform-spaced-ground-read.md)
  separates the starts. [Part 3](2026-12-14-sole-uniform-spaced-ground-lower.md)
  lowers the observations and
  [part 4](2026-12-14-sole-uniform-spaced-ground.md)
  gives the proof induction.
* At unary names the large prefix
  may sit on an arbitrary argument.
  Use [a separate ceiling](2026-12-14-sole-uniform-spaced-unary-system.md)
  on a symbolic prefix. [Part 6](2026-12-14-sole-uniform-spaced-unary-return.md)
  prevents return to its argument.
  [Part 7](2026-12-14-sole-uniform-spaced-unary-read.md)
  identifies the argument even
  when the opposing parameter
  was unknown. [Part 8](2026-12-14-sole-uniform-spaced-unary-transfer.md)
  transfers proofs to the extra
  system without increasing rank.
  [Parts 9](2026-12-14-sole-uniform-spaced-unary-lower.md)
  and [10](2026-12-14-sole-uniform-spaced-unary.md)
  lower the ordinary bound, using
  retention at smaller ranks also
  in that extra system.

## Moving the observation to t

In every complete block on a
rigid second input, position
e=d−t displays the actual first
input. The same holds when the
second input has a positive
prefix, since the first product
is already rigid. Use e for the
position d−2 in the tests of
parts 1–3 and 6–7. In particular
a unary action of level m shows
count l on its argument by F,
then dl+e left choices, then F,
for l≤m−2. The two spare blocks
in part 7 are unchanged.

Here are the other dependencies.

* In a ground run the **last**
  zero of the first complete
  block is at e. At every later
  position within that block
  V_j≠x by minimality of t,
  and only the leaf x gives n₀.
  Positive complete blocks have
  no zero. Within block k>0 the
  first observation of n_k is at
  d−max{j : V_j=x}. Thus the
  shift and Y tests of part 2
  both work, even with repeated x.
* The freshness argument used
  there needs a zero e choices
  after U or a K with first index
  above one. At U this holds on
  any prefixed second input, and
  at K it holds on a rigid one.
  At K(1,j) with j positive the
  second **product** still yields
  a nonstack observation and the
  walk reaches H_j after d−1 steps.
  Later slots can now display j
  itself. They already satisfy
  the bound j+h on stack indices.
  K(1,0) uses the same low
  calculation as before. The
  one-step freshness argument
  therefore puts any forced zero
  strictly after e. In part 3
  the remaining margin of 2d
  still suffices.
* In part 5 a layer I on special
  first input retains special
  syntax even on a stack second
  input. At t≥3 the preceding
  product is rigid or has count
  one. Thus the special operand
  is attached directly or within
  one layer retaining it by its
  final y. All subsequent products
  attach directly. This proves the
  required nonpurity. No change is
  made to the first product in U
  or to the length of its left path.

No adjacency of the observations
is required. This is an ordinary
proof. [Lean](SoleUniformSpaced.lean)
checks the opposing-walk implication
under the observation hypotheses.
The [unrestricted problem](../research/questions/Q005.md)
is **open**. Can we recover a
sufficient observation inside a
slot when there is no literal x?
