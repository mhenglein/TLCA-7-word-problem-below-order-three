# Independent inspection of the two-name system

13 December 2026 · [issue 107](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/107) · [source at 4aa33f9](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/4aa33f92ab3715d6d78739457ae96ca1b72bb6fd/formal)

An independent reader checked [Erasure](../formal/FrontierResearch/Erasure.lean) and [Two](../formal/FrontierResearch/Two.lean) statically against the input language and [ordinary proof](../notes/2026-12-13-two.md). They found no critical proof or scope error.

**Restoring names.** The reader initially described the hypothesis of `restore` as singleton fibers. I asked for a second check of its exact type. The reader corrected that description. The actual hypothesis is agreement of two renamings k,l on every i with f(i) = 1. No injectivity is needed. The singleton-fiber assumption belongs to `Separate.lift` for the separate three-name proof. The two-name proof uses `Separate.move` to recover the same head step before marking. It then applies both renamings to that step. At a probe, `allow` marks the fresh variable as permitted and `extend` preserves agreement there. This correction leaves the verdict unchanged.

**Extracting tests.** The reader checked that `remove` works even when the other side permitted the probe. The extraction and marking equivalence use both directions of full conversion. The comparison applies both erasure checks with the same chosen name. The reader checked the rewrites that compose the two constant maps in the soundness direction.

**Bounds and quantifiers.** In the converse, `marks` extracts the two witnesses from a single small reduct. `collapse` maps the new variable to 0 and all old variables to 1. The open theorem takes two reached, bounded inputs. The mixed theorem has no extra hypotheses. The reader checked the dual rule for each possible mark and the two negative controls. The inventory at this revision includes 170 declarations, of which 26 are new. The new reports use only the named standard axioms. No mechanical run was performed by this reader.

The integrator read back the constructors and theorem statements. No disagreement remains. The existence of failure relations has no effectiveness condition.
