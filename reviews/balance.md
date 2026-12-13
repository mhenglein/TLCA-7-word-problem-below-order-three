# Independent reading of the reversal product theorems

13 December 2026 · [issue 156](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/156) · [a449d3e](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/a449d3e7f6d68a9881e7edb77eb7500a9ba8e6f6)

The reader compared [Statman's question](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html) to both order-two atoms and the translation. Verdict for [C053](../research/claims/C053.md) was positive within its scope.

- [Balance](../formal/FrontierResearch/Balance.lean) uses right-associated towers. The second reversal is needed for matched prefixes and the single extra left prefix gives residual zero. The reader confirmed the reduction, preservation of the outer context, confluence and strict weight descent at zero. For positive residuals they checked βη normality and injectivity. The controls include (13,12) versus (7,7), (11,12) versus (12,12), and (5,9) versus (8,3).
- [FiniteBalance](../formal/FrontierResearch/FiniteBalance.lean) quantifies over arbitrary functions from lengths to finite states. For the weak claim the reader checked the stack predicate, preservation of the nested application on P alone, and both the diagonal and the larger-left case.
- [The one-letter table](mixed-sign.md) is a separate ordinary argument. The three mixed impossibilities here concern one fixed summary for all lengths.

The review checked the axiom inventory, with no custom axioms or normalization assumption. The reader did not run a build and flagged the missing ledger and review files in the pinned proof revision. The integrator supplies those separately and checks the full candidate from a clean checkout.
