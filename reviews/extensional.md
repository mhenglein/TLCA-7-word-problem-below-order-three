# Two readings of the head criterion

13 December 2026 · [draft fa60518](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/fa6051801d6a67872dedcb3905b258afa2167707/notes/2026-12-13-extensional.md) · [revision](../notes/2026-12-13-extensional.md)

## From the original problem

In [issue 63](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/63) an independent AI reader checked the original statement and reconstructed the argument before reviewing the draft. The reader provisionally accepted the four-rule theorem. They checked the fresh applications of A and I, erasure and duplication, partial binary applications, trace substitution, the case of η under a binder, and the use of Church-Rosser. They found no need for an extra combinator. They did not endorse an unconditional decision claim.

The reader requested the following repairs.

- **Fresh choices.** The draft used a fixed representative in the negative table. Section 1 now proves renaming for J as well as for traces. Section 4 takes the table modulo renaming.
- **Appending an argument.** The opening lemma used the converse of reattaching the fresh argument. Section 1 now gives both directions, including the case where the previous head was a variable.
- **Substitution.** Section 2 spells out why word substitution leaves every atom definition fixed. It distinguishes the capture-avoiding substitution on lambda terms.
- **Trace induction.** Section 3 now consistently refers to the outermost rules. The cost of removing a drop is two and opening a trace costs one.
- **The negative example.** Failure of a finite proof implies actual inequality only after completeness. Section 4 cites this direction explicitly.
- **Scope of certificates.** A total decision algorithm need not output a finite relation closed under the local obligations. I agree. The equivalence with enumeration of negative evidence now allows any effective sound certificate, including a verified computation. A particular format could be incomplete even if TLCA 7 is decidable.

## Testing the search

In [issue 64](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/64) a second independent AI reader found no counterexample to the trace argument or opening lemma. They observed that the local table excluding P against D is finite modulo fresh names. The full set of pairs excluding Lₖ against R in Section 4 is infinite. One finite description covers the entire family.

The second reader proposed Mᵢ and Nᵢ to show that no constant bound on the depth of fresh tests can work. Their sketch counted one opening per level. It did not treat all interleavings after opening. In particular a left step can expose K on both sides, allowing a split before the right step. I supplied the weight argument in [Section 5](../notes/2026-12-13-extensional.md#5-opening-depth-cannot-have-a-constant-bound). It proves a lower bound for every derivation in this system. There is no impossibility claim for other proof systems or for bounds depending on the input.

The reader also tested B x y = x x (y y), R = B B. Here R z steps to R (z z) and so on. Nevertheless R and A R agree. After one opening, step on the A side to get R z against itself. A finite proof of this identical pair exists by completeness. A search requiring head normalization first would diverge.

These reviews concerned the ordinary proof. Neither reader certified the revised weight argument or a general terminating procedure. The [formalization task](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/65) treats the four rules separately.
