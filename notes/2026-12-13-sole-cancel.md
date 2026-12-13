# Split at equal final rank

13 December 2026 · [issue 252](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/252) · [Lean](../formal/FrontierResearch/SoleCancel.lean)

Fix P x y = (x x) B(x,y) with B a fork whose leftmost leaf is y. Use arbitrary closed application trees over this P. Write ≡ for unrestricted βη conversion, S(a) = P a, D(a) = a a, R = P P, F(a) = B(P,a). Use [the rank](../research/claims/C086.md), zero at P, one plus the rank of the left child if positive and one plus the rank of the right child otherwise.

**Theorem.** If r(u) = r(v), then

    s u ≡ t v    iff    s ≡ t and u ≡ v.

For instance the optional chain in [A137](../research/approaches/A137.md) starts with trailing arguments P and P. Split immediately. Then cancel the two P prefixes. The chain is unnecessary. The rank hypothesis matters. R P ≡ R F(P) in one step but P and F(P) have different ranks.

## First splits

Use the [four rules](../research/claims/C019.md). Rank is invariant on open comparisons too. A closed word is bare P, partial S(a), or saturated. A saturated word has an application as its left child. Two saturated words must reach a split, since head steps preserve saturation and a fresh test requires a ready side. For saturated operators the split recovers both children by restoring earlier operator steps.

A partial cannot equal a saturated word. Indeed rank forces its input a non-bare. A split would equate P with an application. A fresh test on z leads to a split of S(a) z against a saturated operator applied to z. If the partial has not stepped, the operator premise gives a shorter forbidden comparison. Otherwise the final argument is B(a,z), of positive rank, against z. These are all choices. This is [separate](../formal/FrontierResearch/SoleProof.lean#L191).

The key observation is that a root step strictly increases the rank of the *last argument*. It replaces u by B(a,u). For u non-bare this adds the positive left depth of B. For u bare the result is an application. The whole rank stays unchanged.

If s and t have rank above one, either an operator is saturated or it is S(a) with a non-bare. Up to the first split each side has the original last argument or has made the one root step to D(a) B(a,u). Its operator D(a) is then saturated. Other steps change only operators. Thus at equal final ranks, either neither root steps or both do. One alone would break rank equality on the last arguments. Restoring any operator steps costs no splits. See `paired`.

## Recovering both children

First D(a) ≡ D(c) implies a ≡ c. The ranks of a and c agree since doubling increases rank by one. At rank zero or one they are identical (P or R). Otherwise apply the preceding observation. In the unchanged case the split suffices. In the changed case a = S(w) and c = S(z). The operator comparison is D(w) ≡ D(z) with fewer splits. Induction recovers w ≡ z and hence a ≡ c. This proves `diagonal`. The same reasoning applied to S(a) ≡ S(c) gives a ≡ c. Indeed a split suffices, or a fresh test and its first split give a cheaper partial comparison or D(a) ≡ D(c). One-sided movement would equate B(a,z) with the fresh z. See `cancel_P`.

For applications with matching operator ranks and matching argument ranks, recover the operators. At operator rank zero or one they are identical. Above one the unchanged case suffices, and in the changed case apply diagonal cancellation and put back P. We can now follow any spine ending at y. If r(a) = r(c) and r(u) = r(v), all corresponding subtrees of B(a,u) and B(c,v) have equal rank by structural induction. Equality of these two outputs therefore implies u ≡ v by repeated operator recovery. This is `recover`. If u and v are both non-bare, equality of the outputs itself forces equal ranks of u and v by subtracting the same left depth.

Return to s u ≡ t v with equal final ranks. If one operator is bare then both are, by separation, and cancellation of P applies. Otherwise the operators have equal rank. Above one, use the first split. If both roots stepped, the diagonal argument recovers the stored inputs and the spine argument recovers the last arguments. At rank one both operators are R. Their states must eventually agree by [the call theorem](../research/claims/C086.md). They start at the same rank, and equal ranks advance to equal ranks by the same rank formula. Strict growth forces the meeting times to be equal. Cancel the common updates by the spine argument. Congruence proves the converse. See `aligned`, `split_iff` and `cancellation`.

## Consequences and precise limit

For R u against R v, look for equal ranks at the bounded times in C086. If there is no such pair, reject. Otherwise choose **any** such pair i,j. The original calls are equal exactly when Fⁱ(u) ≡ Fʲ(v). Indeed each call can advance to its chosen state, after which the theorem applies. This is `meeting`. No choice among residual comparisons remains.

For S(a) u and S(c) v with a,c non-bare, expand both once. Saturated splitting and diagonal cancellation give the exact conditions a ≡ c and B(a,u) ≡ B(c,v). If u,v are both non-bare this amounts to a ≡ c and u ≡ v by the spine argument. The new proof does not assume independence of the x input in B.

These are local equivalences. They neither prove termination of the resulting recursion nor supply a strict decrease in the original Lean proof cost for *every* recovered child. In particular comparing S(a) u with h v for saturated h can require the new request B(a,u) against v. Also simultaneous expansion with just one bare final argument can give coincident final ranks only after the steps. We have no decision procedure here for all mixed updates or for arbitrary proper binary bodies.
