# Independent challenge to the reduction for mixed words

13 December 2026 · [A058](../research/approaches/A058.md) · [issue 147](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/147)

The read-only reviewer examined [df94751](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/df94751e267b7013dc656b6953d146d31b7ade86). They accepted the occurrence-count obstruction under nonerasure but requested further justification before accepting the reduction. They explicitly rejected extending it to the entire input grammar. The example (K I) (D D) in the note comes from that review.

- They asked why variable heads can be projected away without changing finite success or least height. Section 4.1 now gives the matching induction on product derivations, including the unary case.
- They asked for a bound on closed stacks inherited inside argument lists. Section 4.3 distinguishes operands available to a product from terms copied behind inert heads and proves both bounds.
- They asked how an original suffix that starts with a affects uniqueness. Section 2 now strips the longest possible run, retaining at least the terminal atom.
- They asked about a divergent operand consumed before a later traversal. Section 5 uses the infinite path in the original context, nonerasure and β confluence along the finite path.

At [229e8e5](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/229e8e5e2f999c4be77e2fb025c5f1ec3bee729d) the reader judged the revisions sufficient as an ordinary proof under the stated restriction. They recommended restating the fixed terminal in the projection lemma. The integrator added that sentence. The [result](../research/claims/C050.md) is a conditional reduction, with no mathematical or experimental answer claimed for the oracle.
