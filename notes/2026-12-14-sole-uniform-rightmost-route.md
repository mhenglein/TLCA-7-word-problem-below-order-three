# Can a composite slot give the stack and prefix tests?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `6f5a71686b4b24d1d3bc340e480c2277df1adeba` · plan before proof

With [a final y](2026-12-14-sole-uniform-spaced.md),
try replacing the earlier x
by any tree ending in x.
Include the first slot.

1. Group consecutive right choices,
   stripping prefixes between them.
   On every active product with
   nonzero operator, try recovering
   the operand at a finite cost
   in right choices. Recover the
   stack level in a complete block,
   distinguishing the zero block
   by a bounded observation even
   if a zero operator adds prefixes.
2. Recheck freshness, both shifts
   and the ground lowering proof.
   In particular fixed terms can
   start with a unary of arbitrary
   index. A test on such a fixed
   term may take more right choices.
3. Obtain an absolute level cost per
   consecutive right walk. Repeat
   the two opposing jumps argument.
   Exclude a raw visited during the
   final right walk using its long
   delay. Include a surviving square
   in any common reduct argument.
4. Check the finite decision via
   [the earlier proof](2026-12-14-sole-uniform-spaced.md),
   use bounded controls, seek
   independent review and isolate
   the first remaining obstruction
   to arbitrary x occurrences.
