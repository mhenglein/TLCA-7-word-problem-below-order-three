# Testing a long prefix on an arbitrary rigid parameter

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `22c3678eeac5bf93fc979bda7d129ceaa342972b` · plan before proof

The [ground result](2026-12-14-sole-uniform-lift.md)
is exact. For a fixed system with a finite
ground restriction, finite stacks and Q,
try to prove the corresponding reflection
for H ↦ σ^N r with arbitrary rigid r. Use
arbitrary active U,Z,S. The problem is
the unbounded rise of indices in templates
on parameters still containing H.

1. Represent σ^{N+c} r by a separate
   value h_c. An application on the left
   is a rigid name R_c(v), mapped to the
   actual high product. Permit direct
   high U and S as needed for literal
   specialization. Check commutation
   carefully at zero, Q, S and U.
   All ordinary **pure subterms** of a
   nonpure symbolic residual should have
   a uniform bound B on labels and prefix
   counts, though their lengths need
   not be bounded. Verify against the
   [cancellation obstruction](2026-12-14-sole-uniform-cancel.md).
2. Try to show that no nonpure expression
   in this domain can agree after
   substitution with a term of bounded
   indices L much larger than B but still
   smaller than N. Use a smallest common
   reduct. To get around growth of a pure
   label near L, project its high witness
   at some intermediate count k between
   B and N. The other side would have to
   supply k on a nonpure parameter that
   matches the pure parameter in a
   smaller reduct. Account for a surviving
   name and for unrestricted H descendants.
3. Exclude a return r≈u[σ^N r/H] on such
   nonpure rigid u. Use a deterministic
   projection on classes as in the
   [finite lemma](2026-12-14-sole-uniform-projection.md).
   Follow a nonpure left child, using the
   right when only it is nonpure. At a
   pure left child protect against a large
   Z or S on that child by the same
   intermediate-count witness, so an
   arbitrary representative always
   reaches a bounded class in finitely
   many steps.
4. Test cancellation of high products
   on arbitrary operands. In lifting an
   actual common reduct, separate a high
   R from ordinary J by the N−2 witness
   returning to r. Deal with high vs
   ordinary U,Z,S and mismatched prefix
   counts. Require actual smaller witnesses
   for induction. Decoding is simpler
   at a rigid H but each issue must be
   checked. If full reflection fails,
   seek a concrete counterexample or
   identify the exact intermediate result
   still available.
5. Check the two bounds and the projection
   argument independently, with static
   readers, finite product controls and
   Lean on a critical implication where
   useful. Then return to the fixed
   comparisons in the positive tie.
