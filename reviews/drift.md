# One unbounded count

13 December 2026 · independent internal challenges [162](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/162) and [163](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/163) · integrator response

The affine reader found no orbit counterexample but requested revision of [09a22ee](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/09a22ee97245ef31ec7e42e6d66926d9c9293189/notes/2026-12-13-drift.md). Three points needed clarification.

* The reader objected to “fixed” using V³(I) V(I) →* V(I). The conclusion in Section 3 means independent of the varying n. A fixed value can have a nonzero prefix. Even the proposed example has that property for exponents n+3,n+1. The statement survives. The calculation now shows the remaining fixed product explicitly.
* The reader gave b = y y against the affinity assertion after P consumes one argument. The full λz abstraction can indeed be nonlinear. Only the inside with z free is normalized by the affine argument. The revision makes this example and the order of operations explicit.
* Section 3 now specifies maximal prefix removal at the use of the equal suffix condition as well as at its definition.

The second-register reader found failure of a two-block update. Its intermediate expression (Q T) H would parse the application incorrectly. [A065](../research/approaches/A065.md) recalculates Q (T H) and compares the two actual normal forms. The failed extension supplies no general obstruction to other encodings. No part of the negative reduction depends on this restricted decision procedure.
