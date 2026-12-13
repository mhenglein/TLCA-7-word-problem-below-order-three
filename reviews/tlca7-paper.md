# Independent reconstruction of the argument

13 December 2026 · [issue 174](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/174) · independent internal Codex reader and integrator

**The reader accepted the revised proof.** They started from [TLCA 7](https://tlca.di.unito.it/opltlca/problem7.pdf), [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html) and [the draft at 71570c3](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/71570c3bfa375bc6222f31a12d05423cb56a133c/paper/tlca7.tex). They reconstructed the argument without reading Lean or the other solution notes. They checked the source machine against [Dudenhefner, Definition 2, Problem 5 and Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).

## First verdict

The reader found no arithmetic or semantic counterexample. They made acceptance conditional on filling in construction details. They recomputed the eight boundary products, the recurrence and the two progressions used for growth and division. They checked closure under reduction below binders in the orbit lemma, the identity update with its self-reproducing left term, and the separation of heights. Their reconstruction obtained the control and both zero tests from the residue. Parity excluded collisions even at independent times. Directed reductions realize the arithmetic. The necessary implication uses a common reduct for full conversion.

## Objections and responses

The [revision at f0d29a1](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/f0d29a1537568bc9872702456da49dde35cf58c8/output/pdf/tlca7.pdf) addresses six points. The Lean implementation already contained the constructions.

1. **Initial quotient.** Pages 5 and 6 remove the low digit of the original input. Copying the rounded value gives T height 6m−6. Applying that to the G stack at 7m−6 gives G height m+1. One decrement supplies the initial m. Compare [quotient](../formal/FrontierResearch/GateChoice.lean).
2. **Row inputs.** Page 6 separates the changing value U from the original input y. Every test and every selected value uses a fresh copy of y. Adding and decrementing contributes m, 1 or 0. The row bit then controls the subtractions. Compare [accumulate and applyRow](../formal/FrontierResearch/GateRow.lean).
3. **Mixed products.** Page 4 gives both orders. For Gᵢ Tⱼ with i greater than j the final T restores one prefix. For Tᵢ Gⱼ in that case G consumes the T stack of height i−j−1. This explains why the two strict cases differ. See [the directed calculations](../formal/FrontierResearch/TowerProducts.lean).
4. **Bounds and unused controls.** Page 6 chooses c = H+4 in the growth lemma on page 5. Page 3 gives the row for every control at or beyond twice the list length. It preserves the factor and sets control to twice the length, including for the empty program. The loop example now states both heights.
5. **References.** The draft linked an earlier proof revision. The final links use [the audited proof](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/8f0b9c19a80f7cec73da151b92ff6b466bbd69b0/formal). The integrator checked all 23 names, line numbers, file contents and six source URLs in the PDF. Page 2 also cites the specific corollary for conversion.
6. **Hereditary order two.** Page 1 and [the bibliography](../sources/bibliography.md#statement-and-related-work) explain the earlier formation rule allowing previously constructed letters. Here each body uses only variables and application. The evidence does not establish priority.

## Second verdict

The same reader checked the [changes](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/compare/71570c3bfa375bc6222f31a12d05423cb56a133c...f0d29a1537568bc9872702456da49dde35cf58c8) and found all six substantive objections resolved. They could reconstruct the construction without supplying an unstated mathematical step. They suggested saying explicitly how many times to repeat each update. The [final wording](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/57dd1107aa7a975db8c18bcd6d807e8575c60ebb/paper/tlca7.tex#L342) does so. The integrator compared that change with the checked row definition and inspected the rendered pages. The [separate reader of Lean](resolution-formal.md) checked the target, source and equivalence. Neither review was external.
