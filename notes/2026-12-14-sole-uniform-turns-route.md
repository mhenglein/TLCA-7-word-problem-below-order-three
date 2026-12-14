# Allow every operator along a selected path

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · base `2ceaaad4da676ee93f364a8a456b9f81d723b11d` · plan before tests

Keep the simultaneous tie, d≥3. Choose any
two maximum records as in §3 of the
[parameter proof](2026-12-14-sole-uniform-inherit.md).
In particular permit a right choice behind a
nonnumerical operator. Test the **other**
branch of such a choice by a finite left
calculation, with the aim of a single uniform
decision theorem for both applications. Do
not assume the selected path is locally leftmost.

1. In each V compute the distance to the first
   unbounded block on a left walk. Ground and
   unary arrivals should be at the same offsets.
   When a high value N occurs in the operator of
   a product, it gives a block at offset zero.
   On the ground side this can be an H layer
   run or a high first K coordinate. In the
   unary case it gives an exposed left child r
   and a right child with a high late count.
   A fixed t≥1 applied to a numerical high starts
   such a block at offset dt−1 by the two product
   formulas. Other operations add a bounded multiple
   of d, a single step or zero, or lead to K of
   fixed size. Check all right counts at unmarked
   positions including those in low layers, with
   the designated y y square included.

2. A ground match to F_q must have a first
   start exactly there and a second one dq−2
   later. Exclude fixed K by a finite analysis
   of the gaps between zeros. Of the possible
   starts in (1), only F_q itself or a large
   H_N followed by the right gap should work.
   A high K(p,t) at t>0 needs a separate third
   start calculation. At E_j on the opposing
   side apply this test d−1 steps later. A low
   t on a high operand cannot supply this start
   because that operand did not contain the
   selected occurrence.

3. Test the same assertions on the unary side.
   Use the periodicity bound P on an exposed
   right followed by a left walk. In particular
   the last point before r in the right child
   of Z exhibits a high count on **its** right
   branch, for every possible V₂. No positive
   residual of this left walk can be equal to
   r. In a finite left part before the next
   large operator all ordinary right children
   reach r or K quickly or fail the outer shape.
   This should detect the second start even on
   a branch which the selected path leaves
   early. Check t positive in both orientations
   independently. No need to infer high label
   separation at lower indices.

4. At j>i the comparison d−1 choices after
   U_j or E_j is already at a later root.
   Use this to drop a spacing condition there.
   At j≤i the high operators in V_f have
   N≥i−1, leaving only N=i−1,j=i for a
   possible spacing coincidence. Keep track
   of literal F_j positions opposite right
   turns and of the terminal when C=0.
   In the E row only inspect an operator
   on the chosen route. Try the resulting
   gate on ties failing previous tests, both
   extreme orders of j and i, and C=0.
   Check the predicted positions against
   actual projection words. Ask independent
   readers to check the two applications.
