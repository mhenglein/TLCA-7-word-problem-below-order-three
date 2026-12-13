# Independent review of equality on the data grammar

13 December 2026 · [issue 188](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/188) · [reviewed patch](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/8e6b7b6ab4d568bdd309eae61c2d93cb6e04fd62) · internal static review

A separate reader confirmed that each expression is an application tree over T and the composite G = D T. The four products and both index orders are covered. The recurrence has enough fuel. The proof of uniqueness uses cancellation of a common T prefix and explicit separation of the two bare bases, including separation from positive towers. The final theorem uses the full mixed βη criterion. The reader found no mathematical counterexample.

The reader flagged three limits. The grammar excludes standalone D. The patch had no integrated audit or receipt. The approach record still described an outline and did not distinguish the base commit. [A087](../research/approaches/A087.md) records the integration checks and the corrected record. The reader did not run Lean.

By inlining, any extra fixed symbol given by a closed tree of the same grammar would remain decidable. This is an ordinary corollary. It says nothing about a symbol outside that closure. In particular the negative answer to the full question does not follow from this subcase.
