# Checking the shared-name proposal

13 December 2026 · [issue 75](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/75)

Two separate read-only agents tried to settle coverage. This is the integrator's summary of the findings. No independent result on coverage or executable correctness is claimed.

## Construction and fixed verifier

The [construction reader](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/77) checked the [initial theorem and proof](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/0aa92d01f17ed85e8885f848a3ff5950a327a4c6/notes/2026-12-13-names.md) through Section 3. Verdict on fixed-program verification: pass. The reader confirmed the use of global equality patterns, copying one witness for repeated arguments, and separate readiness records for the same tag. A step record must be joint because a target can reveal names missing from the source state.

The distinction between an application and a head step matters here. Application cannot introduce a name from outside the child slots. A head step can recover names that were lost while computing the source application. The fresh probe uses the former fact. The step rule uses the full joint record. The reader also suggested that a repeatedly ready term might have to erase newly supplied names. No proof was supplied.

## Attempted refutation

The [counterexample reader](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/76) considered long sequences of probes, including a persistent ready side facing a growing word. An unbounded list of names on one side need not force a discriminator retaining all of them. A split only needs one failing child. The reader did not exhibit a family where the comparison could demand any of several old names at once. Limited exploratory tests were not independently logged or used as evidence. The candidate argument about what can be retained on returning to readiness is still unproved.

## Limits of the reviews

The mathematical reviews concerned the original question and the fixed verification rule. The examples and discussion in Sections 4 and 5 were added later. The executable cross-check is tracked by [issue 80](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/80). The bounded graph argument has a separate [review task](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/79).
