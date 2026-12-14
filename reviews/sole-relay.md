# Independent review of the moving and repeated requests

14 December 2026 · [issue 379](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/379) · [original note](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/b4c1906adbced9d1a2664f6c102ffe4b1ea5a94f/notes/2026-12-14-sole-relay.md) · [revision checked](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/6650345ace7c81e6fd2ad7381982081ba62b300e/notes/2026-12-14-sole-relay.md)

A separate read-only Codex reader checked [A265](../research/approaches/A265.md), [A266](../research/approaches/A266.md), the first product construction and [C121](../research/claims/C121.md). The initial verdict was **not ready**. The reader found no misalignment cycle in an independent finite check with all nonempty sets of words R Lⁿ R for 0≤n≤8 after removing simultaneous starts and the forbidden one-step phase. This finite result did not answer the proof objections.

## Five objections and responses

1. The claim about a rigid first product needed the operand categories. The [revised induction](../notes/2026-12-14-sole-relay.md) treats two nonstacks first. At each stack index it then treats a stack on the left for all nonstack prefix counts and only then the opposite order. A positive stack applied to a nonstack gives a prefix. A zero stack may add to existing prefixes. A repeated T uses a named clause, without expanding it during multiplication.
2. The new projection lemma explains precisely what survives equality. Expanding a rigid root preserves category and outer prefixes. The two exposed J terms admit a common reduct with the same root. Projection therefore preserves equality of each chosen child and all finite observations. An arbitrary name need not survive expansion.
3. The phase argument now gives the states and transitions for any set of allowed n. An interior R can only finish a word. After an unmatched start the next two R choices require a word R R even if the two sides change their choices independently.
4. The star versus zero calculation applies to one Y against the right child of an opened Y when the last entry is T. For any other opposing rigid term use the actual observations. A match at this test still requires the child comparisons.
5. Different indices for F and Z, different constructors, prefixes, matching parameters and the two rejections now have explicit instructions. The finite set argument applies between Y openings. No set of all iterates of H is enumerated.

**Recheck passed.** The same reader accepted the induction for every prefix count, the projection lemma, the two phase states, the scope of the observation test and the decision cases. The reader also queried the earlier shortcut rejecting a positive request against F or Z and the possibility of reaching a stack. The shortcut in [the first note](../notes/2026-12-14-sole-mixed-orbit.md) is valid specifically for one final T. An F has a finite rigid right path and a Z has a periodic right path there. The general algorithm has no such shortcut. The first note now states that restriction explicitly. Taking a right child can reach a stack. The observation sequence only records that child and continues on the rigid left.

The [article reading](requests-paper.md) checked the final argument separately. These are ordinary proofs for the specified one-letter family.
