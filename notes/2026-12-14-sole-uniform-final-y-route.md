# Are any observations before a final y necessary?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `6f5a71686b4b24d1d3bc340e480c2277df1adeba` · route before proof

Try extending [the consecutive
rights proof](2026-12-14-sole-uniform-rightmost-ground.md)
to every d≥4 with V_d=y. In
each remaining first-return tie
there is a y x bottom. Thus
there is an x in a slot that
can be reached as an operand.
Take the minimum ρ number of
left edges inside a slot to
such an x.

1. Try proving that reaching a
   new stack inside an intervening
   layer costs more than ρ left
   choices, using its last y.
   Recover the positive level
   of a block with just ρ left
   choices after entering the
   slot. Recheck the start,
   freshness and alignment tests,
   using a positive level even on
   newly encountered ground names.
2. Use the analogous bound on
   reaching a high prefix inside
   a unary slot. Allow a bounded
   number of right walks per jump.
   On meeting a raw inside a slot
   test its parameter must then
   have a jump to the original
   one. Try forcing the opposite
   inequality by comparing a later
   high observation with a slot in
   the original delay. Leave enough
   layers on both sides.
3. Check how the thresholds change
   in both rank inductions. Seek
   a uniform decision on the
   stated family. Test the path
   bounds by independent controls
   and formalize the new point
   of possible circularity. Check
   all assumptions by review.
   Leave the unrestricted problem
   open unless separately solved.
