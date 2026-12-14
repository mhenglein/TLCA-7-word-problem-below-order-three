# Any final y after at least three slots

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-final-y-route.md) · [review](../reviews/sole-uniform-final-y.md) · ordinary theorem

**Theorem.** There is a uniform
decision of untyped βη conversion
for any two finite nonempty
application trees on the input
letter

    P x y = x (y V₁ … V_{d−1} y),       d≥4.

Every V_j can be an arbitrary
binary application tree on x,y.
Both words may diverge. **No
earlier leaf slot is required.**

## Procedure

1. Take V_d=y. If V₁=x use
   [the first-slot decision](2026-12-14-sole-uniform-two.md).
   If there is no x occurring
   as a whole slot or as a right
   child within a slot, the body
   has no bottom pair y x. Thus
   use [the first-return decision](2026-12-14-sole-uniform-exits.md).
   In fact the necessary pattern
   (y^s x) y for a positive tie,
   s≥2, already contains y x.
2. Otherwise use [the two-bound
   construction](2026-12-14-sole-uniform-spaced.md#algorithm).
   The product calculation and
   exact comparison with βη use
   the same hypotheses as there
   except for the observation
   of x, which is replaced below.
   Compute ρ as in [part 1](2026-12-14-sole-uniform-final-y-cost.md).
3. Use the same ground ceiling
   H₀ with [part 2's revised
   thresholds](2026-12-14-sole-uniform-final-y-ground.md).
   As before take b=H₀+h+1
   on measured indices where h
   is the height of y V₁ … V_d.
4. Compute g₀ from these ground
   data by [the original level
   estimate](2026-12-14-sole-uniform-spaced-unary-system.md#2-two-kinds-of-bounds).
   Take g=(20h+100)g₀. Compute
   M at any scale by [part 4](2026-12-14-sole-uniform-final-y-opposed.md).
   Take G=100M(g). Use
   [part 5](2026-12-14-sole-uniform-final-y-retention.md)
   for δ and w, then take i₀
   above 200M(G)+δ and covering
   all input U,Z indices. Use
   H₁=i₀+2w+1 as unary ceiling.
5. Use the original finite support,
   U edit and [finite comparison](2026-12-14-sole-uniform-spines.md).
   Neither the proof ranks nor
   a successful pair of adjacent
   bounds must be found by search.

## Why hidden occurrences work

An x can be consumed as an
operator. Use only occurrences
which are entire slots or right
children. Among them take the
smallest number ρ of left
choices *within* a slot. A step
to an operand may take many
right choices. The [consecutive
rights calculation](2026-12-14-sole-uniform-rightmost-ground.md#1-a-right-walk)
explains the case ρ=0. See
also its [prefix version](2026-12-14-sole-uniform-rightmost-unary.md).
Neither argument for ρ=0
requires an adjacency hypothesis.

For positive ρ the same allowance
of left choices gives an important
distinction. Inside a slot one
can read the current level. On
entering a whole new layer one
would have to spend at least
one left choice **before**
entering any slot that could
give a new level, since the
last slot just gives y. Part 1
makes this reasoning precise
even in a product that creates
further layers. Part 2 uses
the last location of a successful
test to align two long runs.
This handles the ground pass.

In the prefix pass a path can
also enter the arbitrary base
of a prefix. [Part 3](2026-12-14-sole-uniform-final-y-prefix.md)
bounds the cost of doing so.
If an opposing long action can
be seen during the slot test,
its parameter must lead to a
large prefix on the original
parameter. Then a later test
forces equality or a large
prefix in the reverse direction.
Both contradict strict decrease
of the minimum size. Part 4
gives this step and part 5
checks the retention argument.
This completes the proof.

## Scope

[Lean](SoleUniformFinalY.lean)
checks the left-cost statements
on finite trees with the rigid
base opaque. The application
to products and the decision
are ordinary arguments. See
[the review](../reviews/sole-uniform-final-y.md)
for the exact assumptions and
bounded checks. The [unrestricted
problem](../research/questions/Q005.md)
is **open**. Can one still recover
the end when the final operand
is attached to a prefixed operator,
as can happen at d=3?
