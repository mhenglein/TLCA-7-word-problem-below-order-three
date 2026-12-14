# First returns to two boundary rules

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `de13b083262b578376c81472d023b44464adf1fb` · route before proof

Try to decide uniformly considerably
more of P x y=x (y V₁ … V_d) with
no placement requirement. In light
of [the previous results](2026-12-14-sole-uniform-guide.md),
assume at least one equal and one
unlike bottom pair and V₁≠x.
The slot with [a single orientation
of core](2026-12-14-sole-uniform-jumps.md)
is a test case. Include its variable
interchange in the same slot if
possible.

1. Use [the direct named presentation](2026-12-14-sole-uniform-brief-products.md)
   with the small counts at one or
   two slots and count one at longer
   lists. Establish every unary path
   to its argument, including when
   a positive stack call intervenes.
   Identify any necessary changes
   of root for using actual projections.
2. First keep all unary equations
   active. Mark only the ground rules
   K(1,n) and K(n+1,0) at large n.
   Compute maxima of the indices
   at the *first return* to such a
   rule, using all intermediate
   positive pairs, ground diagonals
   and stack calls in unary rules.
   Separate the four cases for the
   directions of mixed pairs. Do
   not assume that a high diagonal
   can be discarded.
3. Bound ground and stack indices
   before the second pass. Mark
   U_{0,n} and C_{n+1,0}. Seek the
   corresponding first-return maxima
   for arbitrary rigid parameters.
   A high occurrence buried under
   an inactive unary root may fail
   to be visible. Check that issue
   even for paths passing through
   another large index.
4. For each pass obtain a two by
   two table of additive offsets.
   Bound small exceptions explicitly.
   Seek a deletion proof using a
   [private symbol](2026-12-14-sole-uniform-jumps-cut.md)
   beyond a finite ceiling. A whole
   region reachable through just
   one root might take the place
   of a single private symbol. Try
   allowing coincident maxima in
   one or both columns. State the
   exact residual ties.
5. Test the maxima independently
   by generating dependencies and
   tracing first returns. Include
   equal jumps, asymmetric cases,
   and smallest slot counts.
   Seek separate static review of
   each transition table and of
   the deletion argument. The
   general question stays open
   without a two-sided proof for
   arbitrary letters.
