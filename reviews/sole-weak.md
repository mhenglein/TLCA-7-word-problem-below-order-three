# Independent reading of the coincidence theorem

14 December 2026 · [issue 329](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/329) · A217 · read-only review by Codex weak_read, recorded by the integrator

The [first reading](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/a85ea7c19d348f34b903e4b3ae810a6dff909435/notes/2026-12-14-sole-weak.md) found no counterexample for the stated singleton. The reader accepted subject to four repairs. This is an ordinary proof and the reader ran no builds.

The reader confirmed the forward translation of a weak step, the low ranks P and R and the two different recoveries after a fresh test. For an update starting at y, or at x at depth at least two, the increased last rank forces a paired decision on the doubles. For B=x G, following the argument that contains z supplies the missing information. The reader checked the loss of information at B=x y and the failure when B erases y.

The [revised proof](../notes/2026-12-14-sole-weak.md) addresses the four requests.

1. Structural induction on a finite four-rule proof establishes the invariants. The separate induction removing fresh tests is on cost for **closed pairs**. It consumes a finite prefix of head steps without an induction call. Induction occurs only after at least one split or test.
2. Left depth counts left-child edges from the root to the first leaf.
3. Rank and free-variable invariance are stated for both weak steps in context and the four-rule derivation. The occurrence of y in G keeps z free.
4. Two bare words agree literally. Rank excludes either other class against a bare word. The separate fresh-variable argument excludes partial versus saturated.

The equivalence concerns one fixed letter and application contexts. It supplies no decision for the weak relation.

**Recheck accepted.** The same reader confirmed all four changes in the revised proof. No further objection remained.
