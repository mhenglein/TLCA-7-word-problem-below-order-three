# Machine implementation review

13 December 2026 · [issue 169](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/169)

A separate implementation worker wrote the machine model and proved high and meets_iff. The integrator compared the four instruction cases to [Definition 2](../sources/bibliography.md#the-source-problem-and-arithmetic-precedents), then checked every table field, both zero tests and the missing case. Only a nonzero register causes a jump. At an unused control the table uses the same default as for a missing address. The representation only reaches normalized controls. No instruction consults an unbounded execution of the program.

The first working version repeated some unused residue arguments and carried a propext dependency through list lookup in the executable table. The short version uses head after drop for that computation, identifies it with the same list indexing by List.head?_drop, and treats both registers in a single case split. One intermediate edit tried to project trans from a natural inequality. Lean rejected it. The corrected proof uses Nat.le_trans. Both formulations passed through the final equation in a local check. Only the corrected module is retained.

The isolated Machine build passed under Lean 4.33.1. The table and start functions have no axiom dependencies. High and meets_iff each use propext, Classical.choice and Quot.sound. The last proof uses two possibly unrelated times. At a halt one extra step suffices even if the initial address was missing. Without a halt the two parities differ. No assumption about the injectivity of the prime coding is needed.
