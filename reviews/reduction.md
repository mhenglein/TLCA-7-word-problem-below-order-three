# Readback of the completed reduction

13 December 2026 · [issue 172](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/172) · integrator check at [83a9ae9](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/83a9ae988cf2405ad8a9a25319a72ab8b3476609/formal/FrontierResearch)

The actual statement read from Lean is

```lean
FrontierResearch.Reduction.reduction_iff
    (p : List FrontierResearch.Machine.Instr)
    (s : FrontierResearch.Machine.Config) :
    FrontierResearch.Lambda.Equal (reduce p s).fst (reduce p s).snd ↔
    FrontierResearch.ReductionSource.Terminates p s
```

## Quantifiers

[Source](../formal/FrontierResearch/ReductionSource.lean) permits every natural jump address, initial address and register value. It accepts a missing lookup, including at time zero. At decrement the zero case advances, while the successor case jumps with the predecessor. Induction in both directions removes clipping from the final statement. The definition of the test does not mention the simulated result.

[Program input](../formal/FrontierResearch/Orbit.lean) applies the same binary atom twice and gives it one data word. The actual update is Shape.fill with y for all leaves. A closed stack is defined by primitive recursion in [TowerProducts](../formal/FrontierResearch/TowerProducts.lean). A universal occurrence test on the binary bodies checks both arguments. There are no unary leaves in the constructed pair, although the target language permits them. The left and right construction differ by exactly one stack prefix.

[ReductionOrbit](../formal/FrontierResearch/ReductionOrbit.lean) uses independent_mixed on the empty list and both whole-run bounds. Passing to the last state at each step is justified by last. The directed path on the argument is copied to every leaf by WeakOpen.Path.fill. The call-to-orbit implication is for unrestricted conversion and height recovery uses open tests on stacks. Neither substitutes weak inequality for beta-eta inequality. The proof of [C019](../research/claims/C019.md) is the relevant earlier dependency.

## Effective construction and tests

The computational path is finite arithmetic, scanning 6^digits rows, finite repetition on each row and recursion on finite trees. Its only reads from the machine are finite table lookups and the initial configuration. It does not execute the machine to determine the size. The theorem for a proposed Boolean test is conditional only on its truth specification. An arbitrary such function need not be computable. Composing a proposed algorithm with the executable reduction would give an algorithm for Problem 5. The external undecidability input is identified in [the bibliography](../sources/bibliography.md#the-source-problem-and-arithmetic-precedents).

Lean 4.33.1 built +FrontierResearch.Reduction. Reduction.reduce and pullback reported no axioms. Reduction.reduction_iff, pullback_iff, yes and no each reported propext, Classical.choice and Quot.sound. The positive control executes a successful decrement, jump and zero case. The negative control proves by induction on a proposed finite path that a pair of successive configurations can never reach a missing address. The examples with initially missing address and a successful register B jump beyond the end checked separately. These are proofs about the real definitions, without a search bound.

Checks and independent reviews for the combined revision are separate from this author readback.
