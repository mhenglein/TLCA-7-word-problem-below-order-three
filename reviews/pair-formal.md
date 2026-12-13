# Checking the two-letter statements against Lean

13 December 2026 · [issue 233](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/233) · [A122](../research/approaches/A122.md)

An independent Codex reader checked the [clean reduction revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/bcff18b0b7037f0abf1b36d21161e304092c1a9c) against [TLCA 7](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html). This was a read-only source review, separate from the [kernel replay](../results/pair-check.json) and the [blind reconstruction](pair-paper.md).

## First verdict and reservation

The reader found no contradiction in the two-letter reduction.

* The binary trees, application syntax and equality of translations in [Lambda](../formal/FrontierResearch/Lambda.lean) have the original scope. [PairOrbit.alphabet and letters](../formal/FrontierResearch/PairOrbit.lean) recursively exclude unary and third letters. They require both arguments of every binary occurrence. The fixed witness is a finite body definition, independent of any instance.
* [Wrapped.synchronized](../formal/FrontierResearch/Wrapped.lean) gives one implication at a common time. [Reflection.reflection](../formal/FrontierResearch/Reflection.lean) recovers a meeting at possibly different times. [PairOrbit.compareStates](../formal/FrontierResearch/PairOrbit.lean) transfers the implications to heights. The [machine lemmas](../formal/FrontierResearch/PairMachine.lean) preserve both directions by stationarity and parity.
* [PairResult.reduction](../formal/FrontierResearch/PairResult.lean#L36) uses one fixed program and the same computable index for both tests. [Enumerate.equal_iff](../formal/FrontierResearch/Enumerate.lean) covers every height, including inputs below the arithmetic bound.

The reader objected to identifying the Lean conclusion by itself with ordinary undecidability. [Hardness.Recognized](../formal/FrontierResearch/Hardness.lean) quantifies over programs starting at (0,2^n,0). The lower bounds include non-recognition of each complement in that model. The finite comparison predicate does not compile a positive recognizer to that model.

## Resolution and scope

After the paper specified the external argument the reader checked pages 1 and 8 at SHA-256 `e782f3dbd72c42ea00b2e6ae77a0be6cd3a3eb0d95c04e4fe9c3f5ac550fc376`. The key is that the following map works for **arbitrary** configurations c of a fixed program p.

```text
N(p,c) = PairMachine.startCode Universal.program (Universal.startAt 0 p c)
H      = PairMachine.finalCode Universal.program
```

[Universal.universal](../formal/FrontierResearch/Universal.lean#L39) accepts any c. Apply [target_iff](../formal/FrontierResearch/PairMachine.lean#L27) and [adjacent_iff](../formal/FrontierResearch/PairMachine.lean#L51) with [verified](../formal/FrontierResearch/PairResult.lean#L28). Equality to W(H) and equality to W(N(p,c)+1) at index N(p,c) are each equivalent to termination of p from c. The ordinary [simulation theorem](../notes/2026-12-13-fixed-sources.md#the-same-interpreter-for-the-pair) supplies p and the varying tape configurations. This bypasses any appeal to universality of the particular unary convention. It remains an external theorem in this release.

The reader also checked the counts in X against [SpineBarrier.exclude](../formal/FrontierResearch/SpineBarrier.lean#L33) and [Appendix G](../output/pdf/three.pdf#page=12). Neither parameter occurs exactly twice. This blocks expression of the old call and leaves the new construction intact.

On the final [paper source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/935ef78a9bb6822feef09f83589900653fd25f55/paper/tlca7.tex), SHA-256 `61a1063ea80d7f141510acee8bcb5e46a4b23715f1c02ddb8ebcdf98715ed263`, the reader checked the added name N(p,c) and the length ℓ of the cleaned interpreter. [Drain.finish](../formal/FrontierResearch/Drain.lean) gives the target H = 1441P + 2ℓ. Both clarifications passed. No substantive objection remained to the stated scope. Printing the full Lean expression for N on page 8 was optional. It is recorded above.
