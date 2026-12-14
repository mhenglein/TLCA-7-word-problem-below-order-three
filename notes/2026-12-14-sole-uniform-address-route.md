# A shared target at both cutoffs

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `3923e7c09acce5e29037c70e3329b2643acce569` · route before proof

Take the positive tie left in the
[first-return test](2026-12-14-sole-uniform-exits.md).
At the two high rules of one pass,
both reach the same two missing
symbols. The one-symbol shortest
proof no longer decides whether
either high rule can equal an
expression built from the other.
Try the **addresses** of the nearest
occurrences of the second missing
symbol. In particular check the
19 simultaneous ties of the earlier
control. Seek a uniform test in
the letter, without ever bounding
the expansion time of the inputs.

1. Use the previous numerical
   returns and ceilings. From a high
   rule on an inert parameter, find
   a shortest projection to the high
   second-family target, avoiding
   both high rules again en route.
   Count right choices first, then
   left choices, ignoring prefix
   stripping. Prove that all minimum
   addresses can be computed from
   the literal syntax for large
   ceilings. Include the outside
   product, stack shifts and calls
   on nonstack operands.
2. Follow the same address from
   a competing representative.
   A last visit to one of the
   two high rules should force
   a minimum suffix. For unary
   rules an intervening expansion
   could have changed the parameter.
   Show that a bounded number of
   right choices prevents a new
   high label on such a parameter.
   Check every rank or threshold
   needed here.
3. If that suffix is impossible
   show how to remove **both** rules
   by induction on finite common
   reducts. Check that the unchanged
   finite comparison applies after
   the joint restriction. Test
   whether affine dependence of the
   addresses on the stage makes
   the condition effective. Look
   for actual cases left undecided
   by the condition.
4. Run separate direct checks on
   the tied cases, seek independent
   proof review and use Lean for
   the critical step of transporting
   a shorter suffix if helpful. Any
   remaining cases stay open.
