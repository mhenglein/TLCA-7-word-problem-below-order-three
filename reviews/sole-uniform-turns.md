# Review of the arbitrary-turn test

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-turns-route.md) · base `2ceaaad4da676ee93f364a8a456b9f81d723b11d`

Two independent readers checked the
[ordinary argument](../notes/2026-12-14-sole-uniform-turns.md)
at SHA-256 `581a239b7db10f36bde44404de39132c517aed47e361b74f71aa77486001bb88`.

* **PASS with clarification**, §§1–3,6. The
  fixed-K test terminates and the third
  compulsory zero excludes a positive K even
  after two starts align. The capped length
  bounds the preceding choices across turns.
  The corollary at R>C>0 needs the distance
  g≤d−2 implicit in step 4. A low t=1 on a
  high numerical operand can otherwise give
  a K(j,0) type at distance d−1. Made the
  distance explicit.
* **PASS**, §§4–6 with the table and finite
  test. The short right child bound covers
  both mixed product orders. The return
  exclusion after arbitrary left choices
  uses actual proper subterms after the ground
  cut. A high U on an unselected continuation
  at j>i cannot intervene since it would
  require d−1 additional choices.

The revised proof has SHA-256
`9090166b4145e783953fed63c9916255bbb776fc77a921a876293cda6a3afc9f`.
The reviews assume the earlier product formulas,
entrances, parameter recovery and ceiling
descent. The [bounded checks](../experiments/sole_uniform/README.md#turns-through-arbitrary-products)
are controls on the table and paths. The
separation theorem is not formalized.

**Next question.** When every chosen maximum
to the F column has a possible match, can a
path to a maximal positive record defeat it?
That path must be followed all the way to
a later assigned symbol in both comparisons.
