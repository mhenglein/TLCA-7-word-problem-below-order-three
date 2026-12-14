# Two arbitrary slots followed by a mixed list of leaves

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-prefixed-route.md) · [review](../reviews/sole-uniform-prefixed.md)

**Uniform decision on paper.**
Given one letter

    P x y = x (y V₁ … V_k e₁ … e_m)

where k≥2, the V are arbitrary nonempty
application trees on x,y and e₁,…,e_m
are leaves including **both** x and y,
one can decide untyped βη conversion
of any two closed application trees
on P. Both inputs can diverge.

Use the [layer decision](2026-12-14-sole-uniform-layer.md)
with exactly its height and four
types of mark. In the derivation
select the last run of identical
leaves and the different leaf
immediately preceding it. With
at least three arguments before
the selected slots, or V₁ not a
right comb, use [the repetition
proof](2026-12-14-sole-uniform-repeat.md).

Otherwise the two earlier arguments
can give a prefix. At a layer with
that prefix, looking for the preceding
leaf may give **another layer**.
In the example y y x x y at x=y=P,
it does. Thus we must first prove
that an equality cannot confuse
these two kinds of opening.

* [Injectivity](2026-12-14-sole-uniform-prefixed-inject.md)
  excludes a mixed presentation
  in both slot orders at each
  fixed ceiling. At the final y
  use an extra right choice.
  At the final x the lost argument
  was necessarily the zero stack.
* [The new projection](2026-12-14-sole-uniform-prefixed-project.md)
  uses existence of one kind of
  presentation as a property of
  classes. The capped proof can
  make this choice on the larger
  ceiling and still recover operands
  at the older one. Its extra right
  choice cannot lead into an arbitrary
  parameter without a detected list.
  This restores the rank proof
  and the same effective bound.
  No test on classes enters the
  algorithm.

The earlier computation refuting
the **literal** recovery at four
slots remains valid. The modified
choice suffices for the decision.
The general [one-letter problem](../research/questions/Q005.md)
is **open**. With only one arbitrary
argument before the two selected
leaves, the initial product could
already be a stack. Can one still
recover the two inputs?
