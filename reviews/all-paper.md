# Blind reconstruction of the extended paper

13 December 2026 · [issue 216](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/216) · internal read-only Codex review recorded by the integrator

The reader began with [Statman’s original](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html), then read [the paper at bf824ae](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/bf824ae2fc145bf0bc41d002dfc6a73a77223e58/paper/tlca7.tex) without Lean, project notes or earlier reviews. The following records the first reading before any repairs.

## First reading and dissent

The reader reconstructed the unrestricted conversion argument using a common reduct and the preserved form of the recursive head, including the special identity update. The arity restriction, independent times, affine table and parity gap matched the original problem. The eight d values were 9, 9, 12, 15, 17, 16, 15, 14. The example from (17292,17293) reached (8648,8648) on the third step. The reader recovered the total stack update and the decreasing representative search, but withheld an unconditional pass on E and F.

1. Appendix E needed an effective cutoff, all base comparisons and an explanation of why no bare D case enters the update.
2. Appendix F needed the exact marks, an explicit first-return invariant and the two entry addresses. Otherwise a transient collision, cleanup or hidden return could invalidate the reverse implication. It also needed to show that every intermediate height remains above the cutoff.
3. On a [separate reading of G](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/01db8b28eee4be021866fbd2a75c9e0fe74b8068/paper/tlca7.tex) the reader reconstructed the count and spine inductions. The statement needed to restrict the arguments to open words, define the count in the syntax and identify the allowed source alphabet and use of the companion criterion.

## Readback

At [49ea9dd](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/49ea9dda7de7949b36236af0eb016ab89962d75e/paper/tlca7.tex) the reader accepted the new separation tests and recursive cutoff. The slopes are computable by subtraction at consecutive periods. Nonnegativity follows from the preceding four cases and the even row formula. The reader checked both pages of F. The recognizer budget, exact output state, temporary two-step cycle and two displayed entry heights resolve the original concerns. Each run uses one fixed padding throughout. The reader distinguished external Turing simulation from the command and interpreter calculations. See the [formal review](all-formal.md) for their actual Lean coverage.

The reader checked the [last scope clarification](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/4cf268fd25ffc37c1523cc137d4e3abc360867f2) independently. The source word may be open. The trailing arguments are open words on the full alphabet. The count is the number of variable leaves before evaluation. The proof relies on the [finite head criterion](../output/pdf/head.pdf). The reader reported no remaining mathematical objection. This is an internal reconstruction, not external peer review. [Rebuild and link evidence](latex.md).
