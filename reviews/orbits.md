# Reading the orbit lemma

13 December 2026 · [review task](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/18) · [argument](../notes/2026-12-13-orbits.md)

An independent AI reader compared cb34857 with the TLCA and RTA statements. They found no counterexample. They checked that P is a proper atom, that the wrapper grammar covers reductions below lambdas and outer η steps, and that the right child of the common reduct witnesses intersection. The B = y case uses a separate η contraction. They checked L L and the second iterate obtained by reducing under a binder.

The revision states the reduction contexts, free-variable condition, zero iterate and binder freshness. The integrator rechecked substitution composition and the degenerate case. The proof needs ordinary βη Church-Rosser. It has no general orbit algorithm and no formal verification.
