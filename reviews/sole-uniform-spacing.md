# Spacing review

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](../notes/2026-12-14-sole-uniform-spacing-route.md) · base `045222b80009ae6f23988223b239d4ab9010f319`

Two independent readers checked the
[spacing argument](../notes/2026-12-14-sole-uniform-spacing.md)
at SHA-256 `c36b76465fc75bca3e650b8cea3e035cf8c1b4ef5c9e08a8470c10c5148805eb`.

* **PASS** for §§1–2. The ground entrance
  formulas also hold at d=3 at both early
  positions. Count only the proper ancestors
  of the selected record. Its own application
  already gives the terminal. A large operator
  preceding a bounded gap can only match at
  the beginning of its run. Its next large
  start must then be exactly dq−2 choices
  away. At C=0 the terminal can itself be
  F_j, hence the distinct restriction there.
* **PASS with clarification** for §§3–4.
  A short walk through the right child in the
  final length test might encounter a later
  label on its way to the parameter. The first
  such root is excluded by higher separation
  since the opposite walk has J roots throughout
  this initial interval. Thus the no-return
  conclusion is used in ceiling equality.
  Added this detail. When j>i use separation
  on Z_{j−1} directly and avoid its rule.

The [experiments](../experiments/sole_uniform/README.md#numerical-operators-over-nested-jumps)
test the witness choice and the projection identities
at bounded indices. The delayed computation shares
the product definitions and is checked against the
ordinary one on smaller examples. It is not an
independent proof of the equations. Lean checks
the abstract parameter comparison under hypotheses.
The unbounded spacing proof is ordinary mathematics.

**Next question.** At equality of the two spacings,
can the entire suffix to the later label agree?
In particular, a left-only route from F_i to
F_{i+R} is much more restrictive than agreement
of the first two run starts.
