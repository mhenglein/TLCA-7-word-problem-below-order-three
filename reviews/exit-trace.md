# Independent check of address projection

14 December 2026 · [issue 381](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/381) · [proof revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/1e4458eb35b00145331cf8c7d227bb6a58825423) · [paper compared](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5a20ae17fcb8df30fdc21da1b21d4d58eed00160/output/pdf/equations.pdf)

A separate read-only Codex reader accepted the generic theorem with the scope below. The reader checked the imports, hypotheses, induction and examples against pages 6, 8 and 10. This reading is independent of the [kernel replay](../research/approaches/A272.md).

## What transfers

* [Walk](../formal/FrontierResearch/ExitTrace.lean#L10) opens a numbered marker without consuming a direction. Taking a child consumes one direction and requires that child to avoid every forbidden marker under full equality. Merely being the initial term carries no such obligation.
* [Projection](../formal/FrontierResearch/ExitTrace.lean#L23) uses the finite comparison, not a bound on walk lengths. The pair case adds the bounds for the two child comparisons. Every walk has a match at the same address with an endpoint equal under all rules. A terminal marker can be lost literally only when its rule is permitted and its number lies within the bound. This is a necessary condition for such a loss.
* [Omission](../formal/FrontierResearch/ExitTrace.lean#L68) requires exclusion of the target rule from the allowed comparison. With the forbidden set empty, apply this implication in both directions to compare address sets. The correspondence between these walks and the paper's sorted addresses still needs an ordinary proof.
* [Transfer](../formal/FrontierResearch/ExitTrace.lean#L94) takes an equal representative of the starting term. Raising any requested threshold by the bound ensures the new route still ends at the same marker, outside both sets. Its conclusion gives existence of routes. Use projection itself when the address must be retained.

## Checks and limits

The reader considered the older counterexamples in [SingleExit](../formal/FrontierResearch/SingleExit.lean) and [ManyExits](../formal/FrontierResearch/ManyExits.lean) and the new loss and transfer examples. The integrator also checked the two positive controls. The four new declarations are [openFirst](../formal/FrontierResearch/ExitTrace.lean#L109), [same](../formal/FrontierResearch/ExitTrace.lean#L112), [changed](../formal/FrontierResearch/ExitTrace.lean#L116) and [deeper](../formal/FrontierResearch/ExitTrace.lean#L126). They exercise the first left choice with and without an initial opening, failure at the empty address when the rule is available, and a representative with an opening below its root. The import order is SingleExit, ManyExits, ExitTrace. The route example uses the earlier boundary result.

[Boundary](../formal/FrontierResearch/ManyExits.lean#L28) assumes closed retained definitions, a condition on roots, distinct exits and avoiding routes to arbitrarily large external markers. These suffice for separation. The restriction lemma on page 6 instead takes separation directly. This distinction matters when applying the formal result. The sorted stack encoding, construction of the paths, index and cost estimates, and decision for [C129](../research/claims/C129.md) remain ordinary mathematics.
