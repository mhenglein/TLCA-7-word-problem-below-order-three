# A growing index behind a repeated x

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `c3bf241099e4068dcfb06ecd80e6a07f32c1e686` · route before proof

Study P x y=x (y V) with the
following grammar, t≥1 variable
at every occurrence.

    E_t = (x x) (x^t y)       x^t y = x (… (x y) …)
    F   = E_t | x F | y F | F F
    V   = F.

Already V=E₁ lies outside both
[bottom tests](2026-12-14-sole-uniform-double.md).
The four evaluations can increase
both the ground and unary indices
by the **same arbitrary amount**.
Seek a uniform two-sided decision
with no normalization hypothesis.

1. Use the [one-slot products](2026-12-14-sole-uniform-brief-products.md),
   spelling out all new names on
   the two growing types of input.
   Establish bounds on the other
   indices and check all ground
   equations including (1,0).
2. Follow the left path of the
   result on two stacks. At (1,j)
   it should lead to (1,j+t) for
   the first core visited in reading
   V from left to right. Try an
   integer decreasing at each left
   projection, with one color per
   residue. First require t to be
   maximal. Check the effects of
   larger side jumps if possible.
3. At (0,σ^p u) look at the difference
   of left lengths of two exposed
   children. A long right argument
   can lead to the same request
   with higher p. Try to identify
   every step on this path including
   the intermediate y operations.
   In particular test if an interior
   step can have exactly the same
   observations as a new request.
4. After a ground restriction find
   a computable bound on the analogous
   observations inside the finitely
   many other left paths. Seek a
   descent through literal opponents
   even though the path from one
   request to the next grows. Prove
   soundness of discarding the high
   rules for both computations by
   induction on actual common reducts.
   Check that the remaining templates
   satisfy the finite lemma.
5. Test all formulae on small actual
   products, including arbitrary
   placements of the chain letters,
   varied or equal jumps and the
   least indices. Seek independent
   review and isolate any unresolved
   alignments.
