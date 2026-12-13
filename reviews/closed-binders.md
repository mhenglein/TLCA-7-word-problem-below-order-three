# Two readings of the first argument comparison

13 December 2026 · [revision ee6ff7f](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/ee6ff7f6f046d82c0d825378ba270929cf734771) · [argument](../notes/2026-12-13-closed-binders.md)

[The table reader](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/36) found no counterexample but questioned the direction from a table entry to a reduction. Invariance alone would prove only the converse. The original realizer induction supplies the required direction. The integrator kept it and made the iteration number, application case and finite reduction explicit. The reader also requested a separate check of inertness under ground replacements. That now includes cyclic equations.

The reader gave the example d₁(a₅) = a₅ for identity. Thus a low operator index by itself does not bound the result. The bound in template construction uses **both** indices below i. The revision states this and builds all templates before any ground equation. Both readers raised the later-argument case.

[The binder reader](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/37) found no counterexample to the reflection or η tests. They asked for explicit free-variable syntax, a standalone binder invariant and the induction on labelled abstractions. The revision separates a reduction inside the function from its application. It tracks old abstraction leaves and all copied leaves of the new argument. It spells out why a sequence of closed equation replacements cannot affect the free probe at the right child.

The readers were independent AI agents. Their reviews cover the indicated revision. The integrator checked the changes. This is a mathematical proof candidate, with no verification in Lean. Neither reader claims a decision procedure for arbitrary mixed inputs.
