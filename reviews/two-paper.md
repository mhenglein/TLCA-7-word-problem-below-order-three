# Reconstructing the two-name proof without Lean

13 December 2026 · [issue 113](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/113) · [first paper](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/93703e4f6df4c4a3d47d05e8da677ab6a3fab8b5/output/pdf/two.pdf) · [revised paper](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/3026016d958e42ec80b94ce77529d0fd08d2b34d/output/pdf/two.pdf)

The blind reader began with [Statman's original](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html). They read only the rendered paper and its imported [four-rule criterion](../output/pdf/head.pdf) for the mathematical argument. They did not inspect Lean, notes or other reviews.

The reader derived the marking equivalence by extraction and restoration, recovered the proof of soundness from the common collapsed probe, and used a one-name reduct on the ready side for completeness. They checked the K example with the choice d = 0. They found no false implication but considered the compressed proof of the one-name lemma a **blocker** for a clean paper.

## Revisions and recheck

* Pages 2 and 3 replace the original family of pieces with the simpler class H of all words lacking a path to a stack. The stack and tree grammars, prefix removal, closure under application and weak steps, and the local invariant now have explicit cases. Closure at a binary root uses the left child's class to recover the stored argument. The proof of confluence now states and proves the parallel diamond.
* Page 1 specifies that both old names, including 0, are replaced. Page 4 explicitly uses the singleton allowed set even for a closed reduct. In restoration the proof uses the shorter premise of the ready rule. No argument extending the original derivation by a split is needed.
* On a second blind reading of 3026016 the reader checked these changes and reported no substantive blocker. Their remaining suggestion concerned a saturated prefix with additional arguments. One sentence on page 3 now includes these in the child-step case. The integrator checked that sentence and the rendered page.

The reader treated the earlier four-rule criterion as an imported result. A [separate formal review](two-formal.md) checks the two judgments against the actual source and [another](ready-formal.md) checks the domain lemma. Neither the paper nor the reviews establish termination.
