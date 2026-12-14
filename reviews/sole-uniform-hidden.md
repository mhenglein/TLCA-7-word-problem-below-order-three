# Reading the side-branch proof

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [proof](../notes/2026-12-14-sole-uniform-hidden.md) · base `028f1822d77a6dd9ed1fed6f2df0df3f6b77b18d`

Two read-only Codex readers reviewed the ordinary argument
against the [mixed case](../notes/2026-12-14-sole-uniform-mixed.md).
They independently investigated parts of the argument and
rechecked the written proof. **PASS as ordinary mathematics**
under the cited earlier results, with the following repairs.
The general single-letter case is outside this review.

* §§1–2. Drop a different unused rule for each proposed
  fixed point. The compared terms have finite distance
  to that literal. Left lengths suffice over the formal
  hole. Composition is cancellative on the right by the
  common-reduct argument. Every nonempty residual of a
  block has μ at least t−1, including with a prefixed
  argument. Overlap forces equal starts. It does not by
  itself imply equal run lengths.
* §§3–5. An early version of the comparison at zero
  missed a positive prefix count staying fixed in both
  evaluations, as at x (y x). It also needed to allow
  simultaneous increases of operand prefixes. Both
  readers checked the replacement induction on the
  larger total count, including one with the specific
  objection. The H_i constructor at level zero can be
  re-derived by the outer J construction. At a positive
  contact the formal operator has the correct remaining
  length. The two-hole bound counts all generated J
  steps, including those within subterms. A nested
  projection inside a unary section costs no new section.
* §§6–9. Both readers checked the linear path to a high
  contact against the quadratic cost from a small literal.
  An E increase charges the next transition and a segment
  is charged at most twice. In the small-coordinate test
  the first version used H+3 intervals after the initial
  delay. This could exceed the stated window of target
  groups when the number n of runs is small and H is large.
  Use n+1 intervals, enough to include slots zero and one
  from the same group. Both phase arguments, including a
  nontrivial period in the list of labels, now fit. The
  fixed successor immediately violates the positive
  restriction after the first group. The swapping case
  uses both directions of extraction in the full system
  before deleting any rules.

SHA-256 of the complete proof before the window clarification
`8895c8b1751e4c5bed7a42afb2b53e199db0634fbc49124b5ad6895c3c90530b`.
Reviewed revision
`ab495a71cf0fa151dcacb6be60252a965a204612b3ecc81669d480a87380b2b1`.
See [direct controls](../experiments/sole_uniform/README.md#hidden-contacts).
The earlier numerical Lean argument for two final copies
of an index cannot be applied to the hidden blocks.
