# Review of the freely passed K comparison

13 December 2026 · [issue 40](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/40) · [revision 8d5671b](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/8d5671b1d04527f74a278966482bd34225646405)

An independent AI reader found no counterexample but requested further details before accepting the argument. The reader treated the [earlier comparison](../research/claims/C012.md) as a premise.

- The test for reaching a lambda runs in the abstract language. Its transfer to decoded terms requires protection. For a lone symbol d₀, the abstract head is inert while its proposed decoding K is an abstraction. The proof now makes the transfer a corollary of the protection lemma.
- The reader questioned the exchange of parallel η and contextual β. The integrator retained the root induction, made the two binder cases explicit and separated iteration of the exchange from the single-step statement.
- The reading of a K inside other closed binders uses the immediate application boundary. Protection prevents that boundary from disappearing around any surviving K. The revised text includes a nested example.
- Every older abstraction is closed in isolation. This rules out substitution of the state into a nested abstraction in the rank induction. The revised text also specifies the finite common alphabet for the final comparison.

The integrator checked these changes. This is a mathematical proof candidate for the outer grammar only. The reader did not check Lean or the earlier proof independently.
