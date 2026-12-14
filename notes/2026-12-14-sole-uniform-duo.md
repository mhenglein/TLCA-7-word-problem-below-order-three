# A literal final y suffices at every length

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-duo-route.md) · [review](../reviews/sole-uniform-duo.md) · ordinary theorem

**Theorem.** Given a letter

    P x y = x (y V₁ … V_{d−1} y),      d≥1,

and two finite nonempty application
trees on P, their untyped βη
conversion is decidable uniformly.
Each earlier slot is an arbitrary
application tree on x,y. There
is no normalization hypothesis,
even on both words together.

Use [the leaf decision](2026-12-14-sole-uniform-leaves.md)
at d=1, [the third application](2026-12-14-sole-uniform-third.md)
at d=3 and [the longer lists](2026-12-14-sole-uniform-final-y.md)
at d≥4. We give the missing
decision at d=2, writing V=V₁.

## The difficulty at two slots

Consider the evaluated layer
A(a,b) with A=y V y. A nonstack
b can be read at the last right
child. At a stack b every right
choice can lead to another
rigid application, even for a
positive stack. A direct readout
of b would be unjustified.

[Part 1](2026-12-14-sole-uniform-duo-products.md)
gives the two possible infinite
right walks. Far along such a
walk, a bounded test can no
longer see the original parameter.
[Part 2](2026-12-14-sole-uniform-duo-orbit.md)
uses a bound on **both** coordinates
of pairs near the largest index.
It distinguishes every sufficiently
large positive index from every
other index. A stack hidden inside
V can also be read by this walk.
[Part 3](2026-12-14-sole-uniform-duo-cost.md)
computes the cost in left choices.
[Part 4](2026-12-14-sole-uniform-duo-alignment.md)
then excludes shifted matches of
long runs.

What if a stack matches a
nonstack? A large positive index
would force a shift of two. For
bounded indices take a path to
the first x in V. A nonstack
match now gives a repeating path
with fixed left children at its
right turns. The first x path
cannot agree with this repetition
when a is large. [Part 5](2026-12-14-sole-uniform-duo-ends.md)
uses the same paths to distinguish
the bounded stack ends. Thus both
passes can recover their ends
where needed.

## Procedure at d=2

1. Use the [first-return decision](2026-12-14-sole-uniform-exits.md)
   when it applies. Otherwise
   V contains both mixed bottom
   pairs and has a nonleaf operator
   by part 1. Evaluate the words
   as in [the two-bound procedure](2026-12-14-sole-uniform-spaced.md#algorithm)
   with part 1's products and
   edit. Exactness uses [C121](../research/claims/C121.md).
2. Compute h as the height of
   A, J₀ and the two costs in
   parts 2–3. Use part 4 for the
   ground tests. First compute
   the onset for displacement
   two, hence b₀ in part 5.
   Take the further tests there
   for the finite set of stack
   ends through b₀. The derivative
   sets are finite by the explicit
   path length bound. Raise the
   starting floors as in [part 6](2026-12-14-sole-uniform-duo-retention.md).
   Use the [ground cutoff](2026-12-14-sole-uniform-spaced-ground.md#4-retention-and-cutoff)
   H₀ and b=H₀+h+1.
3. Use b for the unary b₀. Form
   g₀ by parts 1 and 6. Use the
   [prefix test](2026-12-14-sole-uniform-final-y-prefix.md)
   and the [two scales](2026-12-14-sole-uniform-final-y-retention.md)
   with g=(20h+100)g₀ and
   G=100M(g). Raise the floors
   for part 5 at both scales.
   Take the resulting H₁ as
   in part 6. No floor depends
   on a recurrent count or on
   a proof for the given words.
4. Use the original finite
   support and [comparison](2026-12-14-sole-uniform-spines.md).
   Part 6 checks the two descents.
   Hence the answer is exact.

[Lean](SoleUniformDuo.lean)
checks the numerical implication
in part 2 given the transition
and observation hypotheses.
The full decision is ordinary.
The [unrestricted problem](../research/questions/Q005.md)
remains **open**. In particular,
can one recover the operand of
a layer whose last slot is itself
an application?
