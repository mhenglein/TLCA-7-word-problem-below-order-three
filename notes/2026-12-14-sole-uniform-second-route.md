# Testing the second slot at a high run

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `2b67581a4f2e7ed654d5ff37f09d8d9430f40d73` · route before proof

Work at V₂=x, arbitrary V₁≠x
and d≥3. The [sibling tests](2026-12-14-sole-uniform-sibling.md)
still have aligned examples, in
particular at first slot (x x)(x x).
Can the displaced stack run itself
distinguish the two proposed
representatives?

1. Look at the first high stack
   multiplication on the walk from
   X_m. A positive operator exposes
   many layers. Each layer with
   rigid second input has n_l in
   slot two. Prove that a term
   freshly evaluated on one zero
   and one high stack cannot match
   a small positive shift of that
   long run. Control low exceptions,
   especially K(1,j).
2. At the other source Y_f follow
   its initial left choices to
   the inner layer. Analyze proposed
   matches to X_m ending just
   before or inside this layer.
   Check separately first slots
   giving a stack and a nonstack.
   Include the opposite orientation.
3. Compare the unary pass, where
   the first source with slot two
   x exposes n₀ directly. Seek an
   effective test from the same
   number of choices, even where
   one sibling remains unconstrained.
4. Apply the tests to infinite
   families including the specific
   remaining example. Seek independent
   review and targeted checks on
   both orientations and limits.
   The unrestricted question remains
   open until all cases are settled.
