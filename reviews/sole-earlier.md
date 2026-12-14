# Independent reading of the earlier cut

14 December 2026 · [issue 363](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/363) · [source reviewed](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/9a989ebb3b6255c6e00826a6be1735662298e82e/notes/2026-12-14-sole-earlier.md)

A read-only Codex reader reconstructed the successor sets from the product. The reader found no counterexample and judged the stated result correct under the inherited exclusions of x x, y y and (y U) y.

* At positive arguments the only possible successors are K(j,i−1) and, when x y occurs, K(i−1,j). At E_b the initial label is F_{b−1}. At Fₖ with k>0 the only possible zero-column successor is F_{k−1}. At F₀ every weight is at most the maximum tail height.
* C=−1 is allowed. The starting b in the increasing chain is at least four, so b+C is positive. The only omitted positive equation at J=1 is the one for E_M. Its right side may contain several large markers.
* Without x y two successive ordinary transitions decrease both indices by one. The bound on the difference gives the return to a small index even when the reverse assignment has a large jump.
* The four examples have (A,C,H,J) respectively (1,1,0,1), (0,0,1,1), (2,−1,0,2) and (0,1,1,2).

The reader requested an explicit j=r case and explicit final bounds on the positive and zero columns. Both now appear in [the argument](../notes/2026-12-14-sole-earlier.md). No objection remains. See [A250](../research/approaches/A250.md) for separate bounded controls. The reader did not perform a kernel check.
