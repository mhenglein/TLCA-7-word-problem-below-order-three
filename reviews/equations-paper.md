# Independent first reading of the working paper

14 December 2026 · [issue 360](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/360) · [first edition](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/17f8d56dc13212a8906ebc0002718c2154c31aeb/paper/equations.tex) · [revised source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/f07620016ae67ba3371f946e3bd0254ae025e9da/paper/equations.tex)

A read-only Codex reader started with [TLCA 7](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html), then used only the LaTeX. No notes, other reviews or Lean files entered that reconstruction. The reader found no counterexample. The initial assessment was conditional on the cited four-rule theorem and raised material concerns about missing proof details. This is a partial result for one fixed letter under explicit tests.

## Responses

* Page 1 counts product-root steps. The fresh head cannot change. Steps inside arguments may change copies of the fresh variable. Page 2 deduces cancellation directly from the common reduct of two singly prefixed words.
* Page 2 now distinguishes induction on a sum of prefix counts from mutual induction on a stack index. Computed children have count zero in the two-D argument. In the mixed case they may be prefixed. The order of the two computations and the further count induction on the left explain why each call is available.
* Page 3 gives both interpretations explicitly. Changing a rigid root from a marker to a J tree leaves the product in the rigid clause. The induction on all subcalculations therefore needs no cancellation of J in the quotient.
* The single-exit lemma explicitly requires distinct reachable markers and a constructor root. Page 4 treats the exit as a free constant. Closing the finite classes is sound, and the resulting finite model separates distinct classes.
* Page 2 tracks every marker created or inherited. Page 4 covers the shift in either run and states the positive range of b. The two-record example lies outside Theorem 1.

The [formal reading](single-exit.md) and [replay](../research/approaches/A249.md) are separate. Neither asserts a Lean implementation of the stack algorithm.

The same reader rechecked the revised paper alone and confirmed that the substantive concerns were addressed, subject to the cited four-rule theorem. The [final clarification](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/0a8f4ed7621e972099772bd2673edfff24aacfb8) spells out the prefix notation, the count at the whole root and why a comparison starting at the exit must start there on both sides. The integrator rechecked those steps against the transfer and separation proofs.
