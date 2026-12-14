# First reading of the one-sided call theorem

13 December 2026 · [issue 323](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/323) · A211 · read-only mathematical review by Codex origin_blind_again, recorded by the integrator

The reader started with [Statman's question, page 1](https://tlca.di.unito.it/opltlca/problem7.pdf), then read only [the first article](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5972c6f400a51442a6510b6c6b5aaf1c89df71b7/paper/origin.tex). No Lean sources, prior reviews or builds were used. Statman's alphabet allows mixed letters. The article restricts all leaves to a single P with body (x x) (y G). Its theorem compares two calls under a semantic hypothesis on the left state. It does not give a decision procedure.

The reader reconstructed the clause for saturated initial s. Compare the states after advancing both calls, cancel the common advances and use initiality to force zero time on the other side. Rank then specifies the remaining time. The special shape G=(x x) U supplies initial doubles of saturated inputs of rank at least four.

The first reading raised four points. The [revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/b32fe00d420d6ddcf05ba5d6e4d6a08c0e8776f6) and source checks address them.

1. Separate the imported characterization of conversion from the consequences used here. Page 2 now derives the first split, its strict cost decrease, preservation of the last argument at a saturated operator and class separation. A partial firing against a fixed fresh variable fails by rank. Page 3 states why the left final argument stays fixed. The four-rule characterization still relies on the cited [earlier proof](../output/pdf/head.pdf).
2. Give the conclusions of the Lean examples. The verification section now gives both signs and the reversed strict rank comparison.
3. Check the older target revision of the source links. The integrator verified all eight named declarations, the two earlier papers and the identity of the formal files across revisions. The [publication record](origin-publication.md) supplies the details. The reader relied on that check for this item.
4. State the ranks of the calls separately from the ranks of the states. The example now writes r(R s)=r(R h)=2.

**Recheck accepted.** The same reader read the revised article without opening Lean. The reader found all four points resolved and no remaining mathematical objection relative to the cited characterization. This review concerns [C111](../research/claims/C111.md). [The formal audit](sole-origin.md) was independent.
