# One or two slots, including every right comb after y

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-brief-route.md) · [review](../reviews/sole-uniform-brief.md)

**Uniform decision.** Given P x y=x (y V)
with V a right comb, and two finite
nonempty application trees on P,
unrestricted βη conversion is decidable.
The leaves of V may be either x or y,
in any order. A right comb is a leaf
or a leaf applied to a right comb.
There is no normalization hypothesis.

1. If V is a leaf use [the leaf
   cases](2026-12-14-sole-uniform-leaves.md).
2. If the final pair in V uses
   different leaves, apply
   [the mixed calculation, §3](2026-12-14-sole-uniform-one.md#3-v-is-a-right-comb).
   That is the only bottom pair
   of y V.
3. At V=x x use [the two constants](2026-12-14-sole-uniform-brief-cycle.md).
   The entire comparison here is
   [checked in Lean](SoleUniformCycle.lean),
   even for open inputs. At Ω=(P P)(P P)
   we have Ω→P Ω. The three applications
   Ω Ω, Ω (Ω Ω), Ω (Ω (Ω Ω)) give
   two distinct values, the first
   repeated at the third term.
4. In all other cases the last pair
   uses equal leaves. Use Comb in the
   [table](2026-12-14-sole-uniform-brief-counts.md)
   and [product proof](2026-12-14-sole-uniform-brief-products.md).
   The four evaluations there always
   pass because there is no mixed bottom.

The other cases here have ordinary
proofs. All steps choose between
effective tests on the given syntax.
In particular there is no advice
depending on V. This says nothing
about right combs with a different
initial pair of operators.

## A further sufficient test

Use the same table and product proof
with A=y V W when either slot is a
nonleaf. At A=y V with V a noncomb,
remove the initial leaf operators
of V. For this test exclude an
exposed (α β) w with all three
entries leaves. Both tests are
uniform when all four evaluations
in part 2 pass. They always pass
when A has no mixed bottom pair.
The earlier [leaf decisions](2026-12-14-sole-uniform-leaves.md)
supply the case of two leaves.

In the finite controls through five
slot leaves combined, the four
evaluations pass at 649 of 1,005
letters within the table. Failure
of the test is inconclusive. For
example, at the two slots x and
x (y x) the final slot can place
a high stack, raised by one, in
the right operand of a positive
product. The [first x decision](2026-12-14-sole-uniform-two.md)
still applies.

The full [one-letter problem](../research/questions/Q005.md)
is **open**. For a single slot the
omitted (α β) w cases with α≠β
have [a periodic decision](2026-12-14-sole-uniform-periodic.md).
Can the stream calculation handle
α=β as well?
