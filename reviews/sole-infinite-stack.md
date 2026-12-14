# Independent mathematical reading of the infinite example

14 December 2026 · [issue 356](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/356) · [reviewed note](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/9c9447fa7001d36b0d4072c296c3d8155f38cc65/notes/2026-12-14-sole-infinite-stack.md)

A separate read-only Codex reader checked [A243](../research/approaches/A243.md) without prior reviews or Lean. The reader found no counterexample. The height of the common reduct really is needed as a second induction parameter when projecting two paths to a single child with the same total length.

The reader verified all three possibilities for reaching second index b+1. When q=2 the index is already there. At q=1 the first two applications produce K(b,b+1), and at q=0 they give K(b+2,b+1). The occurrence of x y then decreases the first index until it is one. Repetition of a high record in the reverse assignment does not give a new label.

The [updated argument](../notes/2026-12-14-sole-infinite-stack.md) states explicitly that the common reduct is forward, why the two leaf restrictions are used, how the indices shift and why all four product clauses retain existing and newly introduced markers. The changes leave the claim intact. No mathematical disagreement remains. Several high records are outside this proof.
