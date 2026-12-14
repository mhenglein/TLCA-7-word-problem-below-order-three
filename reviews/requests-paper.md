# Reading and publication of the growing argument paper

14 December 2026 · [issue 383](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/383) · [six-page draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/8981b11021689585e34a748aaac9b545700a3a8a/paper/requests.tex) · [eight-page revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/d3f98cde70954dcc8a5e96c81c02e4d20aede8b9/paper/requests.tex)

A separate reader first read [Statman's question](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html). The reader then reconstructed the argument from the LaTeX alone without consulting Lean, notes or other reviews. The article concerns a single restricted alphabet. The earlier answer to the original question is separate.

## Initial reservations

The first reading judged both value implications plausible given the transfer result but did not accept the termination argument as sufficiently detailed. The reader requested the value sorts and application semantics, parallel reduction with duplicated parameters, finite closure in the presence of Z, the periodic observations and the two shortest phase examples. For d=3 and T last, the zero rule recreates Z₀(r) in a growing context.

The reader also took the last paragraph to claim Lean certification of the algorithm. The draft said “ordinary proofs”. The revision now states explicitly that the algorithm has no Lean verification. The transfer is a proved dependency, [Lemma 2](../output/pdf/copies.pdf) and [SolePrefix.criterion](../formal/FrontierResearch/SolePrefix.lean#L148). A single prefix cancels because a common reduct of two such words must retain the prefix.

## Revision

Pages 2–3 spell out evaluation and rule instances. Page 4 gives the parallel diamond and the projection lemma. Page 5 constructs the finite list closed under taking subterms and opening only F or Z at the current root. It shows why the growing context in the example is discarded. Page 6 gives the left spine calculation, including the period two inference and d=3. Page 7 handles the two rejection rules and all changes of position. Page 8 works through the two-right-choice case and the d=4 choices.

**Recheck passed.** The same reader accepted the parallel diamond including copied parameters, the finite set construction for the zero rule, changes of n on a branch and the worked cases. The reader explicitly withdrew the earlier reading of the Lean claim. The only further suggestion was to clarify “two words” in Lemma 3. The [final edit](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/135fd99769ae5640ffb8f7806546c6bcc6c09189) specifies two finite application trees on P. The integrator inspected the changed page and checked the seven other rendered pages against the revision. The theorem remains restricted to this list.

## Publication checks

The [editable source](../paper/requests.tex) uses inline references and the [standard build](../README.md#papers-and-build-instructions). With Tectonic 0.17.0 use an empty directory as output, SOURCE_DATE_EPOCH=1797120000, cached packages, deterministic mode, one process and a 75 second limit. Rebuilding from an archive of just the revised source gave the identical [eight-page PDF](../output/pdf/requests.pdf).

```
SHA-256 062bec96d1f7f2777424358099aa5969666db8371e9102511a26ee2b7a4439a9
```

Inspected all pages, including the equations, page breaks, controls and references. The article uses A4, 11 pt Latin Modern and 3 cm margins. The external destinations match the first edition, four pinned project targets and the original TLCA problem. See [issue 386](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/386) for the integrated revision and public checks.
