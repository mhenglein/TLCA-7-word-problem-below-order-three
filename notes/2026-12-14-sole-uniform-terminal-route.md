# Recovering the end of a long product

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `e6fb77882b45bc2ca78e07163264938903128ca6` · route before proof

Can the [second-slot observation](2026-12-14-sole-uniform-second-run.md)
recover the entire operand of a high
action? Take V₂=x, d≥3, V₁≠x
with x occurring in V₁. Work in
each pass of the first-return system.
The goal is a criterion for comparing
terms even after the path has entered
a slot. If the criterion holds, try
using it to reflect comparisons at
a smaller ceiling.

1. In the last layer, slot two should
   distinguish a stack from a nonstack
   input. For nonstacks check the count
   by the length before a second high
   action and recover the stripped
   parameter.
2. With a stack n_j the required
   comparison now involves the stripped
   result of n_j acting on V₁(high,n_j).
   For positive j try following the
   first occurrence of x, choosing the
   left part whenever it contains x.
   Test whether the initial number
   of L choices increases strictly
   with j. At zero, a pure y tree
   can become a stack. Try counting
   right choices as well as left
   choices to detect that change.
3. Justify the tests by equality
   observations, including free
   names, low pure subtrees and a
   parameter containing high names.
   Check both ground and unary cases.
   Use targeted computation and an
   independent proof reading. Record
   any failure of identification.
4. If identification works, test
   the consequences at required
   suffixes and for moving the
   ceiling. The unrestricted problem
   remains open.
