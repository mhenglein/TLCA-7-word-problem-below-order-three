# Independent reading of stored high states

13 December 2026 · [issue 296](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/296) · A184 · mathematical reading by Codex high_reader, recorded by the integrator

The reader checked [the proposal](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/4d69586b5c11cf73ae9395f2522aa63b0c52491e/notes/2026-12-13-sole-high-state.md) from the definition of rank. A G base has rank two and every step along the left spine adds one. The last rank of a positive advance is bounded by b. If the new state is high, its predecessor must have been saturated. For a high V(s) from a low advance, both children of the root have rank at least r(s)>M and the operator is saturated. Hence [splitting](../formal/FrontierResearch/SoleProof.lean#L89) separates the high initial and advanced states. The reader checked cancellation of two positive times, the two zero times and the excluded mixed example.

## Conditions raised in review

The initial verdict was conditional. The [revised domain check](../notes/2026-12-13-sole-high-state.md#closure-of-the-finite-set) addresses three points.

1. The entire new word F(s) has height at most L+bL. Every R V(s) including its application node is a subtree. The bound on the argument alone would not suffice.
2. At a non-call a≠P. The base D(a) V(u) has saturated operator. The note lists the remaining locations of any new call and gives the bound via the preceding proof.
3. The reader asked whether doubles used for partials remain available. One suggested explanation assumed all stored inputs of partials were small. That condition holds only at specified sites. As in [the cutoff reading](high-cutoff.md), a proof on the doubles certifies a single pair of arguments even outside the domain. The search needs D(a) itself only as an actual child of a non-call expansion.

**Recheck.** The reader accepted all three amendments, including the distinction between a stored pair and a certificate on its doubles. No objection remained on the points raised.

The new comparison and the extension to arbitrary trees of y leaves are ordinary mathematics. No new formal theorem was checked by this review.
