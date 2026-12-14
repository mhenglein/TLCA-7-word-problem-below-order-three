# Reading the moving zero parameter

14 December 2026 · [issue 389](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/389) · [first reading](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/16b31436abb690fe4ecb7b187ff906c7cb30b721/notes/2026-12-14-sole-substitute.md) · [revised proof](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/9b4a018fd1a92170fee028be6d5ed2f8c2f485ed/paper/requests.tex)

The independent read-only Codex reader accepted the positive-entry count distinguishing request indices, including zero. The U contribution at Zₖ is Q₀(Z_{k−1}(r)) for positive k, while at zero it is Q₀(J(r,n₀)). The former has a decreasing subscript. The latter needs the moving request comparison. The reader accepted the three cases of the limit contradiction and both phase calculations locally. Even when d=3 the first observation after R,L distinguishes a star from the growing run of zeros.

## Objections and revision

The reader questioned the lack of a decreasing nesting measure, the finite list of contexts and the proposed simplification to a single spine. In the sole-U case, R from Q₀(p) has Q₀(J(p,n₀)) as its right child. The left spine at that position never visits this new request.

The [original proposal](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/cad7e8ea0513ee2e2527c02cf952c845d76b6e7a/paper/requests.tex) checked every path to depth n. In the [shorter test](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/3117383a51159840f9315313d535f56573ee159e/paper/requests.tex) the visible argument is **the old p**. At the right child in the example two left choices reach p. On the next right choice comparison enters the new request, so its parameter now becomes J(p,n₀). The left path need only see the current input to the context. The comparison never needs to recover a future parameter from an earlier spine.

[The new Lemma 12](../output/pdf/requests.pdf#page=13) gives the list of contexts, the fixed left offset and the proper subterm argument after leaving a request path. No stabilization of the earlier Y nesting is assumed. Once the side enters a parameter it descends through a finite constructor term over the original parameter in S. It must stop or revisit S before another request. Lemma 13 excludes infinitely many visits to S on an infinite branch. The step after R in an unmatched comparison reads the observations after R,L with an offset of one, exactly as needed on page 14.

**Recheck passed in substance.** The reader accepted the use of the old parameter, the proper-subterm descent without a nesting measure and the offset of one on the right pair. The remaining editorial suggestion concerned which parameter copies lie on the left path. The invariant needed is existence of one copy there. In a formal rigid context the only possible forms here are the formal input itself, J with a rigid left operand and Q with a rigid parameter. There is no K. The latter two forms decrease syntactically on taking L. This proves the assertion for the listed contexts.

The integrator did not adopt a stronger suggested wording that every other copy lies below a new request. For instance J(p,p) in the calculation of A(p,p) has a second copy off the left path with no intervening request. The proof uses the first copy only.
