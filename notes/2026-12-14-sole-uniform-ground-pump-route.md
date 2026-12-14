# Lowering the ceiling on ground proofs

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `0016f56ec4b9893d9c7bea87b2ab9e90c72b1bd9` · continuation of the [ceiling route](2026-12-14-sole-uniform-pump-route.md)

## Question and tests

Can one compute the ground cut for
P x y=x (y x V₂ … V_d), d≥3, with
arbitrary V? If so the [one count](2026-12-14-sole-uniform-advice.md)
would need only the unary list. Try this
proof or identify a failure on actual
terms. Do not assume an algorithm for
any of the individual questions.

Use [ground replacement](2026-12-14-sole-uniform-ground-prune.md)
with fixed positive stops a,s. Write H
for the ceiling on active F and E, and
i=N+δ for an inner cut well below H.
The desired shift is from (i,H+1)
to (i−1,H). Success at a mark means
having an equal explicit J in T_i with
only the indicated equations active.
Choose a pair i−1,i with every success
at i−1 under H already successful at i
under H. First try to justify this by
the downward shift at fixed H. A bound
on the number of changes matters here,
not a way to recognize the chosen i.

1. Work on classes modulo H. Use the
   fact that a free K has well-defined
   H+1 children whenever activated.
   Give an H+1 comparison a proof by
   corresponding children, reflexivity,
   or a common unary name on a smaller
   parameter proof. Include residuals
   along the unary left path as proofs
   of successively smaller ranks. Demand
   only *left* projection to decrease
   rank at unequal classes. Arbitrary
   right projections at a survivor
   need not have this property.
2. At ceiling H alone check lowering N
   for two symbolic aliases and for
   having a small representative.
   Keep the same restriction on ground
   rules. At a raw F higher than the
   ceiling there is no opening. When
   open, a shift down should require
   only the correspondingly lower rules.
   The zero-free tail consisting of
   layers 1 through N−1 is needed as
   an extra symbol for this step.
   Check separation, exclusion of
   a bounded middle range and transfer
   of a comparison of two tails by
   prepending one layer. For a Q with
   arbitrary stack index, use the run
   test and the observation following
   that run to exclude an intermediate
   index, allowing a fixed slack in N.
3. Prove three implications together
   by rank. Two symbolic representatives
   that become equal at H+1 agree after
   lowering N at H. A symbolic one with
   an opposing small representative
   gains a small representative one
   step lower. Two small representatives
   already agree under H. Use the last
   assertion for pure comparisons in
   the first, with strictly smaller
   child obligations. Use the first
   at a marked opponent in the second.
   Use the second at an explicit J
   opposite a mark in the third.
4. Check the difficult survivor case
   when the common unary name is
   present only up to H equality.
   Reconstruct its action on shifted
   symbolic expressions by the shift
   at H alone. Go left to the parameter
   or to an earlier aligned raw term.
   At a mark encountered at an internal
   position use the same argument on
   the path starting at that mark.
   This may require the extra tail
   in step 2 even for U₀. At a raw root
   instead use the full long left walk.
5. Test the decisive parts independently,
   check stable proof obligations, and
   record any weakened result. A ground
   success alone would still leave two
   competing unary columns.
