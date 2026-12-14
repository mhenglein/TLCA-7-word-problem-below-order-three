# The last competing match on a path to a missing target

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `f99196f7562574a46655d34645e7f76b69df06b4` · plan before proof

The [previous test](2026-12-14-sole-uniform-slices.md)
looks only at separate parts with one of the two
maxima. Try to cover the remaining tie by requiring
agreement with a **particular slot** of the other
row, reached by a particular choice of projections.
The goal is a uniform decision for the letters covered
by the new argument, including divergent comparisons.
The [counterexample to cancellation](2026-12-14-sole-uniform-cancel.md)
makes a comparison of arbitrary subterms unattractive.

1. Use the simultaneous two-column proof at its
   ceiling, on K first and unary rules second.
   Suppose a row equals a low representative.
   Along a chosen path from it to X or Y,
   take the **last** proper vertex matching an
   instance of the other row in the basic set.
   Transport the suffix from this instance.
   Can either current rule be necessary again
   before the endpoint? Check same-symbol returns,
   arbitrary parameters, membership, and the effect
   of a replacement on an intermediate set.
2. Infer that the path from the other row has
   to follow one of the branches actually supplying
   the chosen label in that opening. In the F row
   the two early slots interact. In the E row
   ground slot two has a layer containing F_j.
   The initial X at C=0 needs a separate test.
   Check whether the first right choice, the
   first few left choices and prefix or stack
   counts already exclude a match.
3. At C=0 look at the F mark in V₂ of the
   [remaining example](2026-12-14-sole-uniform-slices.md#6-scope-and-a-remaining-obstruction)
   and the letter in the cancellation note.
   Compare the entire run to the candidate
   (including the last attachment), and try
   other choices of X or Y if needed.
4. Test these conditions on both applications
   independently. In particular a prefix or stack
   mismatch does not automatically transfer from
   one application to the other. Use direct products
   on small instances and check the abstract
   implication separately. Seek independent review.
   Leave any genuinely surviving case explicit.
