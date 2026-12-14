# Checking periodic prefixes

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [proof](../notes/2026-12-14-sole-uniform-periodic.md) · base `16e10dd960a75f6e63b81d039ab436d4b53c4993`

A read-only contributor supplied the phase obstruction and
the case analysis. Two other read-only mathematical readers
reviewed the written argument independently on disjoint parts.
Both passed their parts as ordinary mathematics. No correction
was requested. Reviewed SHA-256
`4b4c8d007173db54427b01e680e96da28d3535bf56452103dd8dcb86ba9c8151`.
Status wording updated at
`9e5e341e20cb714b769d3340b926f13309bf85f00ef1c585af228c775a6c0fce`.

* §§1–2 and §§5–6. The E,G equations on representatives
  precede the definition of W. Free label exposures have
  fixed parameters at bases. No ordinary frame can introduce
  a stream. Principal projection is well-defined on classes.
  The exceptional zero-column cycle contains B and no J.
  At α=y,j=0 only w=y needs a G rule. At j>0 neither mixed
  order needs its own answer. The stack-pair trajectory
  table covers both orientations. A transition to (1,0)
  can occur only at the first product of the core, so the
  stream is applied to w before an outer stack is needed.
* §§3–4. The λ induction determines a single possible index
  and decreases at each recursive call. The three orders
  of k,h in the Y case exclude unintended trims. In the
  last core case a cycle using two phases is excluded by
  m≥1 and the absence of the exceptional G cycle in that
  orientation. At m=0 only one phase occurs. This also
  covers the full exchanged chain.

[Finite controls](../experiments/sole_uniform/README.md#periodic-prefixes)
include the inconclusive preliminary test and its repair.
No kernel verification of this argument is claimed.
