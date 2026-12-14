# Checking pure combs and finite comparison

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · base `de5c6c1d99a6f110a16c37862e628704e510ccb6`

Three independent read-only mathematical reviews cover
[the finite lemma](../notes/2026-12-14-sole-uniform-frames.md)
and [the pure-comb extension](../notes/2026-12-14-sole-uniform-diagonal.md).
A fourth reader separately supplied the designated self-product
approach at a single y y argument. The combined statement and
its checks have ordinary mathematical status.

* **Finite lemma, PASS.** Every rigid subterm carrying the
  parameter must reach it by principal projection. A ground
  comparison with just one such side can then be rejected
  before expanding the ground base in the cancellation
  argument. Free unary names preserve this projection.
  Clarified the finite set of symbols retained, SHA-256
  `c711102f090f9e396137e6ba55025d9c14ff15ae1060b3cac1462ab13e691ecf`.
* **Products and final restriction, PASS** at SHA-256
  `071b683dba825434a6b95331227c377449d940a22c6a9f91c851d988ff972139`
  subject to §§2–4. This includes the lexicographic induction,
  d=2 special product, contraction and representative directions,
  F and Z cuts, and the hypothesis on ground siblings. A pure
  Y in position two is excluded in checking the second product.
  Leaving S unrestricted through the Z descent is important.
* **Positive cut, repair required** at the same revision.
  The entry df can be identical at a wrong shorter second
  index f. In particular when V₂=x x alone, the first entry
  of W₀ is 1. The fourth observation of K(2,e−1) and
  K(j,e−1) for large j is 1 in both cases. The reader
  supplied the replacement. Use the next run of index e−1,
  which starts strictly inside the longer group. For f>j
  use the dj entry since j is large. The correction works
  also after shifting a small first index and at d=2.
  The other tests in §§2–4 passed, including the projection
  against a diagonal and both uses of extraction.
* **Repair reread, PASS** at
  `0279dd4c8e65e4836b95cacdccdb9544df43091c2dacba3c4dc41f3aa8f47770`.
  The earlier [local proof](../notes/2026-12-14-sole-uniform-local.md)
  compares to a zero or star here, so f≥2 still suffices in
  that grammar. The revised §3 is used by the reverse and
  forward extraction steps and the stop comparison in §4.
  No numerical bound needs changing.

[Controls, including six collisions](../experiments/sole_uniform/README.md#diagonal-products)
use an alternate numerical support predicate and a path search.
There is no Lean verification of this extension. The general
[one-letter question](../research/questions/Q005.md) remains open.
