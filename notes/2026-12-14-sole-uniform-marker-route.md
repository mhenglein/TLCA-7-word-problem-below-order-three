# Can a large input be treated as a fresh variable?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `b5b915346d5623b54411179ca8f92a75e7e50574` · plan before investigation

The [example](2026-12-14-sole-uniform-mirror.md)
defeats every bounded projection depth.
Use a common new letter H to describe
a large input n_N on the ground or σ^N r
with arbitrary rigid r in the unary
comparison. At a fixed tie the numerical
highs are obtained by adding bounded
numbers of prefixes.

1. Seek a reflection theorem on bounded
   syntax. Do equalities between words
   on P,H after either substitution of H
   already hold for a fresh variable H?
   Limit the comparison if needed to words
   containing a missing mark. Use a whole
   run as a single move and check its end,
   also when it meets a prefix or a stack
   rather than a rigid value. Allow low
   closed subterms without assuming they
   normalize.
2. Even if reflection holds, compare the
   terms in the free variable. Test the
   weaker principle that a proper piece
   cannot supply the entire opening of
   the other column in an actual candidate.
   In particular one candidate for F is
   V(F) against A(E). A literal E name
   may already be synthesized with a few
   leaves, but the selected piece has to
   carry the missing marks independently
   of opening such a name.
3. Search for a counterexample, including
   cases in which a high marker comes back
   to its initial position under a full
   run. Compare the turn equations with
   a direct evaluator. Use the abstraction
   in a sufficient effective test if a
   general assertion fails. State exactly
   which decisions it gives at the tie.
4. Seek independent checks on the two
   applications, the critical implication
   and any computations. Timer or fuel
   exhaustion gives no negative verdict.
