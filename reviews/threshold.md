# Review of the second-prefix cutoff

13 December 2026 · [A059](../research/approaches/A059.md) · [issue 151](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/151)

The independent reader of [c0a2ca3](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/c0a2ca3c4a0c56824104aca93b79d8db6ec2fd27) gave a conditional acceptance as an ordinary proof. They found no counterexample and requested these clarifications. The integrator made and checked the revisions in the [note](../notes/2026-12-13-threshold.md).

1. Section 1 now proves invariance of the root record and proof height under changes to variable heads and argument lists.
2. Sections 2 and 4 trace the stored components of arbitrary lists. Section 2 substitutes the actual variable-headed input into the computation on a fresh variable. Section 4 uses both exclusions, x x and y y, for its index bound.
3. Section 4.1 gives both inductions explicitly, including the zero case and the restriction to inputs p or 0 at a closed right leaf.
4. Section 4.2 proves preservation of success and sign through every subtree when a sign set increases.
5. Section 1 connects the first two binder calculations to [C049](../research/claims/C049.md) and gives the literal-containment argument for propagation of failure.

The verdict concerns the mathematics of the cutoff. The finite screen does not resolve its own timed-out cases. No Lean formalization of C051 is asserted.
