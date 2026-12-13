# Definition and proof review of the three-name comparison

13 December 2026 · [issue 103](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/103) · [reviewed revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/39811ce51a52012df7fc6cb27e72ac46f2719a24/formal)

An independent reader inspected the pinned source and definitions without building or changing it. The reader checked the scope against the original question. They found no critical error in [Separate](../formal/FrontierResearch/Separate.lean) or [Three](../formal/FrontierResearch/Three.lean).

* The two inputs of the closed theorem have the original mixed type. Its conversion predicate is the unchanged unrestricted βη predicate.
* The reader checked all cases of the lifting argument, the weak reduction before restoration, the composition at a probe and the quantified `Fin 3` choice. The bound survives child selection, any head step and all three probes. The one-name result is used only to justify the choice. The proof does not require computing its witnessing reduction.
* The reader checked both ready orientations and the dual rule. One failed test is necessary at a failed ready comparison. The existential relation may be restricted to reached, bounded words and is not claimed finite.
* The reader verified the two closed controls and the K wrapper around the collision example. The inventory at the reviewed commit had 144 entries, with 23 new reports restricted to the recorded subsets of the standard axioms. There were no placeholders.

The reviewer repeated a concern about the scope of the ready-subword statement in the disjunction paper. The reviewed branch predates the paper. [The revision on main](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/ffaab852eab8de2330581307a333b031fbe1e2fb/output/pdf/disjoin.pdf) already restricts the statement to the words before substitution and gives the counterexample after substitution. See [the paper review](disjoin-paper.md). No change to either Lean file was needed.

The integrator printed the constructors and read back the two implications and the domain of the negative witness. The [joint check](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/106) includes these files. No decision claim follows from the name bound.
