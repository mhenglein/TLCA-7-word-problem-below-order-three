# Checking the whole-tree argument

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [note](../notes/2026-12-14-sole-uniform-mixed.md) · base `f88eba30c2502bbaeb335ceedaf18385c0450deb`

Two read-only mathematical contributors first investigated
the product and the unary extension independently. Each then
reviewed the other part as written, with the reader of the
product also checking the constant stages. Initial note
SHA-256 `ceba8fea722aeccd08b4b571f350cccb858554d0203fe00f329d711b89ee8fa5`.
Both returned **PASS for ordinary mathematics**, subject to
the cited results and the following clarifications.

* The ordinary F₁ occurrence assertion must exclude D when
  the jump spans the first two positions. At V₁=y x and V₂=y
  the D opening has F₃, and F₂ need not survive. The higher
  jump is still below the finite cut. The right-comb test,
  representative h_{t+1}(V₂(P,P)) and ordinary H cases check.
* Use −∞ for an empty maximum over positive pairs. G can be
  −1. Both one-orientation cuts, signed shifts of positive
  weight and stage closures passed. At R=0, L>0 the F_k
  used between E_s and E_{s+L} is unassigned and belongs
  to the next set.
* The length recurrence computes stripped lengths on source
  trees. At a right zero stack the rigid-operator case gives
  J and the prefixed case a unary root. The formula adds one
  in both cases. The bound for intermediate gaps includes
  the additional dp from the first product. The selection
  may be the entire A when d=2. Both comparisons satisfy the
  requirements on finite ranges, projection and termination.
  Take all maxima over the inputs and retained active K
  definitions before adding unary rules.

Revised SHA-256
`2bd34a0e0254922e1c6b8147dcd75b24b26033a964565c454bca8ae88141f0aa`.
[Checks and bounds](../experiments/sole_uniform/README.md#nonleaf-first-argument).
The positive tie with nonleaf V₁ needs another argument.
