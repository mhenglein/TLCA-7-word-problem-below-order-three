# Independent check of alignment and low markers

14 December 2026 · [issue 370](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/370) · [text read](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/56dc7ea23cbff2528b74ab5a11deb59e91b4bfdc/notes/2026-12-14-sole-hidden.md)

A separate read-only Codex reader reconstructed section 1. The reader accepted the alignment proof, including the terminal E₁ and F₀ cycle and the short return to the second full run at F_{h−1} or F_{h−2}. The verdict was conditional on clarifying the following points.

* A first index of h alone does not separate a literal marker. The initial head at E_h is F_{h−1}, which is excluded by the spacing of two aligned runs. Rigid nonmarkers can also use a positive offset.
* At k=h−1 the only zero-column record in Y is (1,0). An application on the left would violate the third subtree exclusion. The shifted marker is F_{h−2}. A positive record with first index one cannot have second index one because that would require x x.
* The finite comparison tree can have arbitrarily many literal markers. Each must be low. Choose a later fresh marker on the walk at an unbounded level. Preserve its address across the finite proof, then project equality down to the first literal marker on the other side.

The integrator checked these points against the successor list and made them explicit in the [revised argument](../notes/2026-12-14-sole-hidden.md) and [Appendix E](../output/pdf/equations.pdf#page=8). No change to the theorem or the route was needed. Verdict **PASS with those clarifications**. The reader explicitly left the two depth bounds and final comparison to the [separate review](sole-cost.md).
