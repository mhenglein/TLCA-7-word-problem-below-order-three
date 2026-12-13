# Reconstructing the mixed decision theorem

13 December 2026 · [issue 260](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/260) · independent internal Codex reading, recorded by the integrator

The reader consulted [the original question as recorded here](../research/problem.md) and then the [initial source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/155861ce29d97d3e8ee62ee84253af2e0fb46b1b/paper/sole.tex). The reader did not consult Lean, previous reviews, notes or PDF. The initial verdict was conditional. No counterexample was found, but the reader requested a fuller account of the finite search, proof cost and the two imported results.

The reader reread the [revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/f9eeba7d461de6033217160a40cdb56dc9c2a95d/paper/sole.tex) before opening any Lean. No material objection remained to the restricted theorem given the two named dependencies.

* The proof uses both directions of the [trace theorem](../output/pdf/head.pdf), including completeness under binders. For the leaf it contracts η at each copy of P and invokes the [unary result](../output/pdf/unary.pdf). These are imports, also verified in Lean.
* The reader initially asked for a quotient by renaming fresh variables. The graph stores only pairs of closed trees. The revised text states this and defines fresh variables and left depth. The four open comparison rules are used in the correctness proof.
* The revised partial argument explicitly inducts on proof cost. Lemma 7 removes a common update by induction on left depth with an arbitrary right branch. The last page specifies the alternatives, ordered path set, calls, preparatory splits and duplicate policy.
* The reader retained a wording concern about steps inside a changed last argument in Lemma 4. Before a first split on two saturated words, only **head** steps are permitted by the cited proof rules. After a root step with a non-bare stored argument the operator is saturated. Each further head step must then act inside the operator. Unrestricted reductions may indeed affect the argument, but the proof here concerns a derivation by the four rules. This resolves the concern without a restriction on conversion.

This reading supports the [restricted working paper](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/200cee47331e9cee14e6a052d25677b4d2ec52fc/output/pdf/sole.pdf). It does not address the larger one-letter question or review the separate proposal in [A141](../research/approaches/A141.md).
