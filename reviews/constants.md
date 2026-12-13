# Independent review of constant functions

13 December 2026 · [Issue 10](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/10)

An independent AI reader checked the restricted grammar against TLCA 7, accepted the triangular lookup bound and found no counterexample to the cyclic-symbol construction. The reader classified the initial argument as a sketch. They requested closure under β steps and exclusion of η, explicit decoding, compatibility for cyclic rewrites under active operators, a table-bound lemma, and a nonterminating confluence argument.

The revision of [the note](../notes/2026-12-13-constants.md) treats reduction under C, all three root substitutions, and decoding of common reducts in section 1. Section 3 checks the label and depth of every local result. Section 4 follows equivalence chains through both children and the positive-depth peel. Section 5 uses single-step diamonds with identities and two finite inductions. This review is mathematical only.

The second pass accepted the table bounds and the diamond argument. The reader still requested explicit closed-image and stripping lemmas. The integrator added both as named lemmas with inductions on the number of forward steps and on the conversion chain, respectively. The reader checked both new lemmas and found no substantive gap. Following their wording suggestion the final note specifies forward contractions and equality up to bound names. No independent Lean proof of either lemma is claimed.
