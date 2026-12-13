# Review of the mixed counted family

13 December 2026 · [issue 125](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/125) · [independently read draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/8f6262aa8d5059980bf3f070f1ccf39c64e6c70f/notes/2026-12-13-tagged.md)

The reader checked the original problem. Conditional on C019 and the output comparison theorem, the reader found no counterexample. They checked cancellation at different heads on open arguments, the three disjoint shapes, the mixed diagonal case, unequal offsets and the final common-count comparison, including index zero.

The reader requested three clarifications before accepting the argument.

1. Advancing to equal lengths is reversible as an equality. [Section 1](../notes/2026-12-13-tagged.md#1-what-a-call-reveals) now says this explicitly.
2. A third-form input C need only reduce to a call W. [Section 4](../notes/2026-12-13-tagged.md#4-recovering-a-word-from-its-diagonal) now replaces just the prefix by W on both sides of the self-extension, keeping C as the first extra argument.
3. A base may remain unchanged at a positive exponent even when the resulting stored exponent is zero. [Section 5](../notes/2026-12-13-tagged.md#5-algorithm-and-termination) now treats each shape on the side with exponent zero after subtraction. The only new bases on that side apart from original state and argument subtrees are leaves of the original application. A bare input makes no recursive comparison.

The integrator made these changes. The independent verdict concerned the draft. [Issue 126](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/126) separately tracks formal verification of the result.
