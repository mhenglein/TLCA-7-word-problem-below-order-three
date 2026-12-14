# Comparing both columns at the tie

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `8095205ff2b52d81d7f0a720ff28df2b2a7829fb` · route before proof

At the suffix obstruction of the
[address comparison](2026-12-14-sole-uniform-address.md)
some sibling of the matched suffix
may have to carry the *other*
missing symbol. Can the same prefix
work at both columns simultaneously?
Test this on all the residuals of
the permuted examples and aim
for uniform sufficient conditions
on each pass separately.

1. Reuse the table and the two
   ceilings at a tie. Make the old
   alphabet closed short of the two
   highest roots so it excludes
   both targets, even if unmarked
   rules elsewhere can reach the
   first. Check the old-argument
   bound with the new definition.
2. Show the minimum address sets
   to the two targets require
   **the same** prefixes when one
   rule can match an old expression
   with a different root. In
   particular test all siblings
   contributing first-column
   minima via the cost difference.
3. In the unary pass use both
   unlike bottoms. Only bounded
   positive stacks should be needed
   for the extra target. Compute
   the minimum words as affine lists
   and include the case where they
   pass through tree products with
   hidden prefixes.
4. In the ground pass investigate
   the long descent from high
   diagonals. Seek an effective
   calculation even if there are
   unboundedly many minima. Test
   separately the subcase of
   short paths protecting the first
   column. If the full calculation
   stalls retain the verified
   subcase with its limit explicit.
5. Compare against direct searches
   where feasible. Seek independent
   proof reading and inspect
   remaining matches. Preserve
   the ordinary and formal distinction.
   The general question stays open
   until all gaps are closed.

### Finite case split added after the displacement check

All 44 ground and 44 unary suffix
matches in the earlier permutations
failed the cost comparison at the
sampled exponents. For the general
four-block family try an exact
calculation on 14 bracketings in
each of 24 orders. Use only right
counts and the last five choices
of each address. Four choices
together with right counts still
left four unary comparisons in a
preliminary trial. Five choices
left none. Show why the exponents
drop out and kernel-check the
finite list separately.
