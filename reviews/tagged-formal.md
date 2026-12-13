# Static audit of the mixed binary comparator

13 December 2026 · [issue 129](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/129) · [reviewed code](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/5ada4b08d99545de5524e869d9a30eadfa82a44d/formal/FrontierResearch)

The independent formal reader found no logical objection to the stated restriction. The reader checked [the source](https://tlca.di.unito.it/opltlca/problem7.pdf) separately and did no builds. Their conclusions assume the established `Traces.open_iff` and `History.history_iff`. An earlier [independent mathematical reading](tagged.md) covered the ordinary proof.

* [Tagged](../formal/FrontierResearch/Tagged.lean) allows arbitrary natural indices, applications and no other leaves. The embedding uses the original binary body syntax. The comparison target [Lambda.Equal](../formal/FrontierResearch/Lambda.lean) uses full βη conversion, including under binders.
* The proof of `cancel` does not require the two indices to be equal. It strips both final arguments and recovers the prefixes through finite head proofs. Applying two variables recovers the bare index. The [shape tests](../formal/FrontierResearch/Diagonal.lean) use a variable that a closed input cannot equal.
* The reader traced the dependence of diagonal recovery on the mixed case, offset test, cancellation, extension test and common offset. Core injectivity comes later. No circularity was found.
* [Describe](../formal/FrontierResearch/Describe.lean) gives the strict bound on the side with exponent zero after subtraction. Other exponents can grow. The sum decreases in each recursive comparison. [DecideTagged](../formal/FrontierResearch/DecideTagged.lean) handles lists in the outermost-first order of Orbit. Supplying an atom on the exhausted side consumes one argument from the other side, decreasing the total remaining length.
* The executable `equal` has no classical choice dependency. The correctness proof uses classical results from the comparison chain. The reader checked the exact equivalence and the controls including the zero index, the final argument and unequal heads.

The proof covers all mixtures of these binary atoms. It does not cover the full order-one and order-two alphabet.
