# A fixed number of active ground constants for each comparison

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `6238c821f4b658b29f5723ca8d8c5390a2e99a9e` · plan before tests

Use [the fixed-letter method of issue 439](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5d1998d83a21c3ca8eff4bd714b25e87add670a6/notes/2026-12-14-sole-boundary.md)
only on the ground rules, with all unary
rules active. The target is an exact
reduction for P x y=x (y x V₂ … V_d),
d≥2 with arbitrary V, including a tie
where [the part test](2026-12-14-sole-uniform-slices.md)
fails. The reduction can depend on two
integers for the letter.

1. Bound K coordinates **and Q indices**.
   Allow every prefix, U, Z, S and every
   stack index. A large Q on the right can
   add a large diagonal. Use the product
   bounds including the separate D opening
   at d=2. Count the ground constants near
   the boundary of the two columns.
2. Prove the retention theorem allowing
   a parameter at the end of an arbitrary
   fixed path through the left children of
   its unary rule. Simply projecting a
   single small representative can leave
   the set along that path. At each step
   use both representatives. Either two
   marked constants meet, or a marked
   constant can use a witnessed J with
   two small children. In the first case
   finish the remaining projections in
   the restricted congruence. In the second
   case propagate small representatives.
   Induct on the same full common reduct
   only after reaching the parameter.
3. Formalize that extra propagation step
   separately and recheck that the output
   comparison has finitely many ground
   rules. The first application must not
   assume a finite set of unary rules.
   Request independent review. State
   separately what remains for an
   unrestricted unary tie.
