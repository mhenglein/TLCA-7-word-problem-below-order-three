# The decision with a final y extends to three slots

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-third-route.md) · [review](../reviews/sole-uniform-third.md) · ordinary theorem

**Theorem.** Given the letter

    P x y = x (y V₁ V₂ y)

with arbitrary finite application
trees V₁,V₂ on x,y, the βη
comparison of any two finite
nonempty words on P is decidable
uniformly. Both may diverge.
Together with [the longer
lists](2026-12-14-sole-uniform-final-y.md)
this covers every d≥3 with
a final y.

## Algorithm and proof

Use the [first-return decision](2026-12-14-sole-uniform-exits.md)
when available. Otherwise there
is a positive tie in at least
one pass, V₁≠x, and the body
contains x y and y x. Thus
the minimum left cost of the
longer-list proof is finite.
The y x is within a slot
because V₁≠x.

Apply steps 2–5 of [that
procedure](2026-12-14-sole-uniform-final-y.md#procedure)
with d=3. Use [part 1](2026-12-14-sole-uniform-third-products.md)
for the products. If the
K(1,0) opening gives Q₀
at the root, inline that
one active equation. Require
each ground floor N used to
satisfy N−1>100(h+2)². Include
the levels of the fixed
template f in part 1 §2,
when present, in g₀ before
computing the other unary
bounds. Use the unchanged
finite comparison.

The issue with this reduction
is that a layer's last right
child can differ from its end.
For example with V₁=y at a
zero end the right children
can be followed forever without
seeing a stack. The obstruction
is confined to zero. [Part 2](2026-12-14-sole-uniform-third-zero.md)
distinguishes it at all required
levels by recovering a periodic
equation. A large observation
at a solution would yield
another with strictly fewer
left choices. At the other
exceptional first arguments
the long initial run separates
the cases directly. [Part 3](2026-12-14-sole-uniform-third-retention.md)
verifies that this suffices
in the two cutoff proofs.
The procedure therefore gives
the required decision.

[Lean](SoleUniformThird.lean)
checks the periodic implication
on classes with the stated
observation hypotheses. The
full decision is ordinary.
The [unrestricted question](../research/questions/Q005.md)
remains **open**. At d=2 with
last y a positive stack can
also lead to an infinite right
walk. Can a period distinguish
its index?
