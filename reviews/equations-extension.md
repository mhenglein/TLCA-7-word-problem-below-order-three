# Reading and publication of the general stack theorem

14 December 2026 · [issue 373](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/373) · [draft read](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/24168003793ba5f18bc6fda6571b69409d939dee/paper/equations.tex) · [revised article](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/2053fb90153578e21acd6a8314c412251cbd3118/paper/equations.tex)

A fresh Codex reader read [TLCA 7](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html), then the article before any Lean, notes or prior reviews. The first verdict was **major revision**. The reader accepted the shape of the product argument but disputed the scope and the sufficiency of the appendix.

## Objections and response

* The paper treats a restricted one-letter follow-up. The reader worried the opening left the original combined question open. The revision states explicitly that the separate [two-letter proof](../output/pdf/tlca7.pdf) gives undecidability for the original βη question and that a single witness remains open.
* Literal address sets can change on opening a marker. In the reader's example a opens to J(z,n₀). The required first-child address already reaches z by a walk from a. Page 6 now defines these sets by a partial operation and proves projection and preservation separately in Lemma 6. The latter uses a proof omitting the equation for z.
* The tail (x (x y)) y puts K(b+2,b) in the definition of E_b, even at the largest exit. This disproves a bound on **all branches**. The proof needs only the left spine. Its next marker is F_{b−1}. Pages 7 and 10 specify the traversal and include this counterexample to the stronger interpretation. Lemma 8 checks both short blocks. Page 8 addresses arbitrary intervening heads and coincident successors.
* The reader questioned a cost bound on arbitrary conversions. Lemma 10 counts only child choices in a walk. Every literal marker of the reached subtree satisfies the stated bounds. Its possible equality to a higher marker is a separate application of Lemma 9. Page 10 applies projection to the explicit addresses q and pq′ in the two orders of the exits. There is no upper bound on conversions.
* Lemma 7 now proves restriction for several exits directly. It requires separation from all other inside trees. The last visit and transfer argument supplies exactly that. Appendix H traces a concrete pair of exits.
* The reader asked to recheck appendix references. The PDF uses alphabetical appendices. The new cross-references use LaTeX labels. The verification section lists both the conditions in the formal comparison and the ordinary obligations. The article relies on the cited four-rule theorem for the conversion step.

See also the [alignment reading](sole-align.md) and the [recheck of six cost objections](sole-cost.md). The earlier [cost revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/59b750f710ef6f3f6e08b4b0749ae0abe956adee) is included in the revision above.

The reader rechecked [2053fb9](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/2053fb90153578e21acd6a8314c412251cbd3118). The scope, off-spine example, distinction between proof and walk cost, projection and several-exit lemma were now accepted. The reader still judged four steps insufficiently detailed, with verdict **NEEDS MATHEMATICAL REVIEW**.

The [next revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/0e6698d4197328aeb0d729bb038100f7bc537282) addresses those four points.

1. Page 7 derives the gap after a zero in a short block. If r entries remain and the next first index is at least two, a zero follows after r+d. For K(1,b) with b≥2 the next marker is K(b,0), so the distance is r+d−1+d. K(1,1) and K(1,0) are the two terminal cases.
2. Page 6 cuts a walk at an arbitrary prefix. Page 8 factors the address just before the first opening in the comparison tree. The matching visited subtree is low up to equality, contradicting avoidance.
3. Page 9 writes the endpoint after opening the last marker as its subtree at p. Each marker at q in the endpoint is at pq in that one definition. This also covers all unchosen branches.
4. Page 10 proves by induction on the walk that reaching an external marker must open an exit. Factoring before that opening gives the required contradiction at positive address length, leaving the literal initial exit at length zero.

The same reader then examined the change from 2053fb9 to 0e6698d and gave **PASS for all four objections**, finding no remaining substantive missing inference or counterexample. The reader recommended making the immediate fact that U_t for t>0 contains no zero explicit. The [last edit](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/c90ac0bcd3d0e0d8fc0c7a6bccf72cab18f8fc57) adds that sentence. Only the page 7 render changed. The integrator verified the sentence against the definition immediately above. The decision remains an ordinary proof for the stated class.

## Publication check

Compare the [four-page edition](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/98becab6dd4fedc2c04238bd8bc46017bddd33e9/output/pdf/equations.pdf), SHA-256 `27c1004ca54e93a5df2d8d8e7fd56b29d30658d8e53fbdd86becdab48ab6468a`, with the [current paper](../output/pdf/equations.pdf) and [editable source](../paper/equations.tex). The new edition states the stronger result at the beginning, retains the shorter theorem and its proof, and adds the general proof as an appendix. The project credit, worked examples, bibliography and all seven earlier external targets remain. The eighth target is [ManyExits.criterion](../formal/FrontierResearch/ManyExits.lean#L107). The other fifteen articles and their PDF paths are unchanged.

Built from an isolated archive of [the corrected source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/c90ac0bcd3d0e0d8fc0c7a6bccf72cab18f8fc57/paper/equations.tex) with Tectonic 0.17.0. Use the [README command](../README.md#papers-and-build-instructions) with SOURCE_DATE_EPOCH=1797120000, deterministic mode and cached packages. The standalone build was byte-identical, SHA-256 `21844b7fe548aab14beb1957e84d605a6ec846640fa7074c7f11187893e18eaa`. Checked A4, 11pt Latin Modern, embedded fonts, 3 cm margins and all eleven rendered pages. Rechecked the affected pages after revisions.

[Issue 374](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/374) gives the exact main revision, public readback and checks. The [one-letter question](../research/questions/Q005.md) remains open.
