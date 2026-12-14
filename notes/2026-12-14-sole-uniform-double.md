# Uniform comparison when all bottom pairs have the same type

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-double-route.md) · [review](../reviews/sole-uniform-double.md) · ordinary theorem

Given a letter P x y=x A with
A=y V₁ … V_d, d≥1, and two
nonempty finite applicative words
on P, decide unrestricted untyped
βη conversion in either case below.
A bottom pair is a node of A
with two leaf children.

* All bottom pairs use unlike leaves
  (x y or y x).
* All bottom pairs use equal leaves
  (x x or y y).

The choice between the types need
not be fixed in advance. Either type
allows both of its indicated pairs
in any numbers. This does not cover
every mixture of the two types.
There is no normalization requirement
or advice about the letter. At d=0
P η-reduces to the identity.

## Proof

The [unlike case](2026-12-14-sole-uniform-guide.md)
already has a uniform decision.
In the equal case, take the
[four evaluations](2026-12-14-sole-uniform-leaves-bounded.md)
for d≥3. At d=2 take the
[short table](2026-12-14-sole-uniform-brief.md)
or [two leaves](2026-12-14-sole-uniform-leaves.md).
At d=1 use the short table, its
right comb result or the leaf case.
In each use of a four-evaluation
test, no zero operator can give a
first prefix to the high leaf since
that would require an unlike pair.

The only remaining case is

    d=1,   V₁=l₁ (… (l_m ((α α) w)) …)

where m≥0 and all named entries
are leaves. For this family:

1. Use [the common definitions](2026-12-14-sole-uniform-double-basic.md).
   The stack product (P P) P gives a
   stream of m+2 phases. Define
   ordinary products first and
   introduce ground equations for
   stream pairs.
2. At [α=y](2026-12-14-sole-uniform-double-y.md)
   take positive stack squares
   separately. At [α=x](2026-12-14-sole-uniform-double-x.md)
   separate the first positive
   stack when w=y. Both calculations
   give effective finite closure
   for the comparison of any two
   auxiliary terms, even before a
   stream is applied to an ordinary
   argument.
3. Recognize a predecessor using
   the number of initial marked J
   steps and the auxiliary comparison.
   At α=x it can be necessary to
   delete an inner argument first.
   At α=y with only y in V₁ use
   [right choices](2026-12-14-sole-uniform-double-pure.md)
   in place of marking. The case
   proofs show termination and the
   stream equation in every sort.
4. Evaluate the words using the
   resulting products. Compare
   by the same finite procedure.
   Representatives give one implication
   and invariance under every weak
   step gives the other by C121.

With the [unlike periodic proof](2026-12-14-sole-uniform-periodic.md)
this settles **every** chain above
a core (α β) w at one slot. In
particular all single slots with
at most three leaves are covered.

The general [one-letter problem](../research/questions/Q005.md)
is **open**. Already the single
slot (x x) (x y) combines the
types, has no final observation
in the slot list and increases
a tested index. Can a joint bound
be obtained when the first positive
operator on a growing argument
has a fixed small index?
