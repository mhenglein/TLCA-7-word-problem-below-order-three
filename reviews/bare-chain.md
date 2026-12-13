# Reading the comparison with a growing stored input

13 December 2026 · [issue 308](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/308) · A196 · independent mathematical reading by Codex bare_chain_reader, recorded by the integrator

The [pinned candidate](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/3d576b4f42388bf93fed200a3af7aa7060bdf5e1/notes/2026-12-13-sole-bare-chain.md) passed the reader's tests of the two main steps. In particular the final ranks at the mixed split are drawn from the disjoint sets {0,p+5} and {p+2,p+3}. The reader also checked the integrator's [family of controls](../notes/2026-12-13-sole-bare-chain.md#a-family-requiring-any-chosen-number-of-continuations). The two comparisons take exactly n continuations. One ends with a bare final input and the other with R.

## Conditions on the initial reading

The reader withheld a final verdict pending more detail. The [updated proof](../notes/2026-12-13-sole-bare-chain.md#the-special-comparison) gives the following clarifications.

* The binary body starts at y at depth one. [SoleGraph.no_cross](../formal/FrontierResearch/SoleGraph.lean#L91) therefore applies even against shallow saturated inputs. No unary-update assumption enters this use.
* When the right context is the leaf y, a left G has rank at most b. This is the different-sort case of the earlier proof. The note now makes the rank contradiction explicit.
* One-sided firing on two partial operators is impossible by class separation. Restoring operator paths retains a strictly smaller bound. A proof on doubles certifies the same smaller pair. Converting that certificate to a direct equality need not preserve its cost.
* The small-site statement is about D(a) alone. Neither Q(a) nor the distinguished E(K(a)) has to be inserted in the ordinary set. The comparison goes back to ordinary pairs only after checking ranks.
* The two test families now name the common left side Q(a). The proof uses induction on n, without any finite depth limit.

**Recheck.** The reader confirmed the binary alphabet and class argument, both sorts in the high-state argument, the strict bound for the returned certificates, and the distinction between an ordinary double and the special chain. The reader found no remaining missing case. This is an ordinary proof, outside Lean.
