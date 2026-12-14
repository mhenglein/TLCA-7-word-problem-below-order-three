# Can one remove the unknown onset on the ground?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `6c60bac9ef5f4c9eb698e7acfef506f01de0e09c` · route before proof

The [fixed-letter decision](2026-12-14-sole-uniform-per-letter.md)
uses three integers. The unary step
needs only a count with an effective
bound. Try to reduce the ground step
to the same form at d≥3, V₁=x.
This would give an effective finite
list of methods containing a correct
one for each letter, with no guarantee
that we can pick it.

1. Use the [positive restriction](2026-12-14-sole-uniform-both.md#2-the-positive-restriction)
   at parameters a,s, allowing s to
   increase to include any fixed proof
   below that threshold. Then let T_i
   bound F by i and positive weight
   at minimum ≤h by i. Always use
   weight max(p−1,q). Use a boundary
   of width h+2 for E and F. Check all
   inactive symbols, the closure of
   unmarked projections and the surviving
   unary argument.
2. Set i=N+δ for a sufficiently large
   **fixed** gap δ. A low J representative
   of a mark might be arbitrarily long.
   Use the [symbolic stack](2026-12-14-sole-uniform-lift.md)
   on just the marked side. Attempt to
   replace the whole J by a symbolic
   one with the same two bounds after
   specialization at all larger floors.
   At a boundary on the opposing side
   use that boundary symbol itself.
3. The main obstacle is in a raw term
   R_c(v). Shift its index to zero first.
   For rigid b at the bottom of the
   N layers, try to reach b on the other
   side from the small presentation by
   dN left steps. No competing F may
   appear after the first step. At a
   late E, require a final right stack
   N−1 that should fall in the gap, or
   a delay on a prefixed input. Test
   its next large start against the
   E slot and bound the prefix count
   using the first zero of that slot.
   Include a surviving U₀ and final Q.
4. Use full symbolic reflection to lift
   each resulting equality and specialize
   it with any larger positive restriction
   that keeps the finitely many pure
   steps. Verify that shifts introduce
   no K stop and no prohibited record.
   Try to combine the two maxima into
   a single computably bounded count
   independent of both words.
5. Check novelty, seek a separate reading,
   and check any stable proof obligations
   or computational controls. Distinguish
   the upward shift of full proofs from
   the unresolved lowering of a ceiling
   in the [earlier route](2026-12-14-sole-uniform-pump-route.md).
