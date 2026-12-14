# Uniform reading of bounded projections at large indices

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `fec6533348f53dd9959dd63d369d2473f68c85f3` · plan before proof

The [slot argument](2026-12-14-sole-uniform-slot.md)
limits intervention to finitely many positions,
each specified by constant data and the running
index i. The suffix may fit even through the first
turn. Check the **other children** at a match.
Can any finite distinguishing observation at
these positions be certified for all large i?

1. On the constructed cases remaining after
   the slot test, compare the positions with
   the competing row itself in each application.
   Search for finite disagreements of exposed
   shapes, stopping on the unary parameter unless
   the earlier high or periodicity tests apply.
   Check which depths grow and what branch causes
   the separation. Record any unresolved cases.
2. Give a symbolic calculus for projections
   from actual products with an integer index.
   Begin with bounded words in L and Rt, retaining
   counts and stack indices as affine expressions.
   A lazy product may be needed to avoid expanding
   high mixed layers which request the same body
   again. Check that any finite calculation given
   by the rules yields a computable threshold.
3. Try run lengths depending on i. Specifically
   include skips by d times a large stack or
   prefix index, exposing its final layers
   directly. Restrict every test to operations
   that can be justified uniformly on the
   concrete products. In the unary comparison
   account for arbitrary rigid parameters.
4. If all competing positions can be excluded
   in this way, derive a decision using the
   earlier descent argument. Separate finite
   certificate checking, a bounded search and
   the question of finding such certificates
   for every letter. Review the rule hypotheses
   and try to break them with small examples.
