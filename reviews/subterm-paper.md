# First reading of the nested-call working paper

13 December 2026 · [issue 306](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/306) · A194 · independent mathematical reading by Codex term_paper_reader, recorded by the integrator

The reader started with [Statman's statement](https://tlca.di.unito.it/opltlca/problem7.pdf) and [the reading copy](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/fea84a867739f7328c967201ba71eb9f2d51fc27/paper/subterm.tex). The reader consulted no Lean, ledgers, notes or previous reviews. Statman asks about the combined alphabet. Here the theorem concerns one letter of the displayed grammar passing two tests. The reader reconstructed the move back to the entire body at decreasing proof cost and checked the page 1 example. It has body height five, input rank seven and both compared ranks nine.

## Objections and response

The reader challenged the strict inequality on the left depth of a high inserted state. Test 1 only requires δ(V)≥ℓ for a non-leaf argument. For example B=y C(y y) permits equality. The strict inequality actually comes from the requested **positive** step. Lemma 3 only requests such a step when its new state has rank at most L. For non-bare s we then have

    r(s)+ℓ = r(F(s)) ≤ L < r(V[s]) = r(s)+δ(V).

If δ(V)=ℓ, the example cannot be high on a requested advance. No restriction on the rank of every possible reduct is needed. The [revision, page 4](../output/pdf/subterm.pdf#page=4) displays this derivation. It does not strengthen test 1.

The other requests concerned the distinction between partial R and saturated R V[s], how to follow an occurrence into corresponding children, the two bare cases, and how to use a certificate on doubles without adding vertices. The [revised source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/b06096b486b34c3914ef54c04aff904c160015fa/paper/subterm.tex) now distinguishes both node types on page 2, specifies the finite closure and rejects outside choices on page 3, and derives the substitution marks by induction on page 4. See also the [independent review of the ordinary proof](subterm-ordinary.md).

**Recheck at b06096b486b34c3914ef54c04aff904c160015fa.** The reader confirmed that all five concerns were addressed. In particular, the strict inequality follows from the bound on requested advances. The reader found the case analysis behind test 2 adequate and confirmed that the least closure rejects outside choices only after proving an in-set choice suffices for completeness. No other objection was raised. This is an internal mathematical reading. [The Lean check](subterm-formal.md) covers the subterm lemma and controls separately.
