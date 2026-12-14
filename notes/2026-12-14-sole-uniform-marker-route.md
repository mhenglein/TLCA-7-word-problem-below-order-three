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

## Further test after the finite observation proof

A ground proof may contain unbounded numbers
of exposures even at a fixed input. Try to
reflect the **actual common reduct** after
grounding h₀ to n_N using a symbolic stack
h_c at each N+c. Represent stripped high
products by R_c(v), without opening past
c=0. Check the following dependencies.

* A bound B on ordinary stacks and K,Q
  indices suffices until entering a pure
  ground part. Detect pure growth across
  an intermediate finite interval by the
  first observation of B+1 in a long run.
  This should work even with arbitrarily
  many left steps before the first high
  subterm and unrestricted other labels.
* Lift a finite common reduct using that
  exclusion and cancellation at the R
  roots. Recheck the nonstack case with
  unbounded prefixes, high-on-high products
  with unbounded shifts, and surviving
  unary roots on a projected path.
* Reflect from symbolic stacks to formal
  words. Only the prefixed R and specified
  contexts of R encode ordinary words. Do
  not decode an arbitrary common reduct
  pointwise. Recover a common reduct for
  the required pairs of children and induct
  on its size. Check possible ambiguity
  at a second product, including high vs
  zero, and the reduction under an R.

If valid this gives exact reflection on the
ground independently of the tie. It would
still leave the decision on open words and
the application to the tie to be justified.

## Validation for the lift

Check the missing-index and intermediate
range argument separately in Lean with
left observations, intervals of excluded
zeros and the fixed-K test as hypotheses.
Use it with a common-reduct induction on
abstract projection obligations. Check
precisely which local implications remain
to be proved outside Lean.

Compare a direct symbolic product evaluator
with the earlier ground one at several
small substitutions. Test raw offsets and
prefixes beyond the baseline, including
the ambiguous last product and both stack
orientations. Check the claimed paths at
the products themselves. A bounded check
does not test all derivations of equality.
