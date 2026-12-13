# Reconstructing the three-name comparison

13 December 2026 · [issue 101](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/101) · [reviewed note](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/f3a54e000d7480b05fedc2adf6f78f029b85b9f2/notes/2026-12-13-three.md)

An independent reader worked from the ordinary proof, taking C019, C025 and C031 as inputs, without opening Lean. The reader found no counterexample to either direction on the stated domain. In particular, the original proof can be mapped under any renaming by fixing 0 at a probe and mapping each raised old name through the chosen distinction. In the other direction the reader confirmed that the ready side supplies a one-name weak reduct and the chosen map separates that reduct. The map is applied **before** probing. Otherwise the fresh variable might no longer be distinct.

The reader requested two clarifications.

* The draft used the indexed probe convention. In the ordinary proof of C019 the fresh name is appended without raising old indices. The revision gives a permutation of 0 through 3 translating these conventions. The temporary 3 is used in the justification by the unrestricted J rules, never at a premise of H.
* Failure of soundness on a given open pair already implies its two sides cannot both be reached. The reader asked for direct evidence. The revision checks the literal list at n = 2. Inside each wrapper all bodies preserve every supplied variable. The wrapper cannot contract at its root. Thus each ready wrapper fails the necessary smallness condition on its own.

The reader also confirmed the joint records for the finite verifier, including different readiness values for the same tag, the head steps with extra arguments and the condition that some test must fail. The reader did not verify a proof of coverage, which remains open. The two clarifications leave the theorem unchanged.
