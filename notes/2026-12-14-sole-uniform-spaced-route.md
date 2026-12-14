# Can the second and last slots be arbitrarily far apart?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `59d53f17bcf22c323f779de9e092328cdde46ce4` · route before proof

Take A=y V₁ x V₃ … V_{d−1} y at
d≥4. Take V₁≠x, with all indicated
trees arbitrary. The [mixed leaf
suffix](2026-12-14-sole-uniform-leading.md)
test need not hold, and first-return
ties can still have aligned addresses.
Try moving the entire comparison one
level down, as in the [ground cut](2026-12-14-sole-uniform-ground-pump.md)
and [unary cut](2026-12-14-sole-uniform-unary-move.md)
with first slot x.

1. Use the [last layer idea](2026-12-14-sole-uniform-terminal.md).
   Now the last y gives the whole
   operand by a projection on the
   actual opening. Try dropping the
   old positive restriction. Include
   all stack indices in smallness.
   The last y should test the
   oversized indices independently
   of the earlier slots.
2. In the ground pass prove the
   separation of long products,
   exclude intermediate matches with
   the two marks and check the rank
   induction with this new smallness
   test. Include the case of a
   surviving unary context.
3. In the unary pass use slot two
   for the high prefix within a long
   action. The last slot gives the
   actual operand at each layer.
   Seek a rank argument allowing
   arbitrary rigid parameters and
   a separate ceiling on special
   symbols. Handle free names at
   both stages.
4. Account for every threshold
   without an oracle. Check the
   implications by independent
   review and targeted controls,
   including both orientations
   of high actions. State exactly
   which ties are covered and
   whether this helps without a
   literal last y. The unrestricted
   one-letter question remains open.

## Additional test

Check every earlier literal x.
After the initial-slot result,
take the **first** such slot t
and change the observation
offset to d−t. Check the last
zero of block zero, the mixed
stack exceptions and retention
of the special input at a late
slot. Include these placements
in the controls.
