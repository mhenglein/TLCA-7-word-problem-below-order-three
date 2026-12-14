# Independent reading of the changing zero appendix

14 December 2026 · [issue 391](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/391) · [earlier article](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/bec000c141a6395c5de329f3a0a797d8e27b5652/paper/requests.tex) · [revision for review](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/9b4a018fd1a92170fee028be6d5ed2f8c2f485ed/paper/requests.tex)

The independent read-only reader first reconstructed the joint alphabet and full βη question from [TLCA 7](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html). The reading then used only the LaTeX, with the stated transfer dependency. The reviewer distinguished the restricted single-letter theorem from the original question and initially declined to pass the proof. The paper cites the earlier two-letter answer on page 1. Only the general single-letter question remains open here.

## Objections and revision

* The reader reported the missing Appendix D. It was the fourth section after the appendix command, “Changing parameters and finite tests”, on page 12. The [new source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/0d77af306dd59880459ca82ec103c82a2ff79933/paper/requests.tex) has a cross-reference and explicit formulas for both Z₀ outcomes as well as the calculation for k>0.
* The exclusion of another route to the target needed a closure argument. Page 11 lists the possible literal heads along the chosen path. The walk from the comparison term stays inside the allowed set until opening E_b. This does not assume that every descendant on every path has the same property.
* Page 13 spells out the transitions in S, why Z₀ is a Q, and the induction through the contexts. It distinguishes the identity change at zero from a change adding a zero, and infinitely many U choices at one from the case with a last such choice.
* Page 14 gives the induction on the pair of positions, including a possible change of the number of left choices at each request. The one-spine test at the next comparison includes the entries needed after R,L.

**Recheck passed.** The same reader accepted the explicit zero rule, both intermediate heads on the chosen walk and the closure argument, the fixed-context induction and both final phases. The verdict concerns Theorem 7 with the transfer lemma as an earlier proved dependency.

## Publication check

[Appendices A–F](../output/pdf/requests.pdf#page=9) retain the original eight pages with one added sentence on page 1 pointing to the extension. The [source](../paper/requests.tex) still uses A4, 11 pt Latin Modern, 3 cm margins and inline references. The five external targets match the earlier edition. The previously inspected pages 2–8 gave identical images at 822 pixels on the long side. All changed pages were inspected. A final render matched all fourteen checked images.

With Tectonic 0.17.0 use [the README build](../README.md#papers-and-build-instructions) with SOURCE_DATE_EPOCH=1797120000, cached packages, deterministic mode, one process and a 75 second limit. The standalone build from an archive containing only the LaTeX agreed byte for byte with the released PDF.

```
SHA-256 ccffc10d7a63dc50eb4f9bfd1ef6f3c381b26a3442bd27bc688b76ee79dcc241
```

The appendix is an ordinary proof. [C121](../research/claims/C121.md) still gives the verified conversion step. [Issue 392](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/392) records the published SHA and public checks.
