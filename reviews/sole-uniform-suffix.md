# Review of the common suffix test

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-suffix-route.md) · base `96548f561828dc10ada1fe931592d59f648e1b92`

Two independent readers checked the
[ordinary argument](../notes/2026-12-14-sole-uniform-suffix.md)
at SHA-256 `74c2149284f99b1991276e7bacffa9e95895b3007b4ac8ecefc32727a895f75b`.

* **PASS** for §§1,2,6. Given C>0, a final
  E predecessor is already later. Only F_i
  can supply the terminal on a ground left
  path through current and lower rules.
  The first literal and its distance force
  the V₂ selection. Since the full lengths
  are equal and all entries positive, the run
  alignment forces equal lists. Clarified
  which tests the §6 example fails. The old
  F spacing condition there holds vacuously.
* **PASS** for §§3–5. The formal matching
  path cannot enter the parameter. A carried
  literal must come from the current Z.
  No-return and higher separation use the
  ceiling equality. Periodicity and the
  prefix observations use full unary equality
  after fixing the ground cut. The reader
  found no additional assumption on r.

After that clarification the proof has SHA-256
`eb48d4b552fb11d7807bb8bd0c060a013622e4333f9fc9b34b57ff146f633d2f`.
These reviews assume the product formulas,
positive restriction, earlier spacing entrances,
right-turn lemma and simultaneous descent.
There is no Lean proof of the new theorem.
The [controls](../experiments/sole_uniform/README.md#forced-direction-words)
check projection identities and the example.
They do not show that a distinguishing sibling
always exists.

**Next question.** Can a matched suffix also
have all the necessary sibling equalities?
In particular the slot containing the E chain
itself is evaluated in the opposite orientation
of the variables on the F walk.
