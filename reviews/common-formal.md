# Formal reading of the simultaneous bound

13 December 2026 · [issue 90](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/90) · [reviewed source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/8088a8e4febc1f6db5d663954892915c88cd5e63/formal/FrontierResearch/CommonName.lean)

An independent reader checked the formalization against the problem and the ordinary argument. This is the integrator's summary. No critical scope or proof error was reported.

The two existential witnesses in `common` precede both universal quantifiers. `Part` includes the root and all application descendants. `Only` counts variable leaves and treats atoms as closed. The reader checked the larger `Loose` family permits all individual variables, but excludes a bare binary at a fork. Its prefix removal, step and ready lemmas therefore cover the crossing cases.

`Can` allows choosing a reduction first. Its step lemma uses open weak confluence and its prefix lemma accounts for all possible steps in a partial binary application. The reader checked the joint condition under arbitrary body trees, steps inside either child and noninjective renamings. In the append case a possible closed stack permits any choice of name. In its absence a one-name reduct can serve as a piece alongside an arbitrary new variable.

The three controls use the same reachable term. Both 0 and 1 occur in separate ready children. One step makes 1 sufficient for all future weak paths. The reader suggested explaining the impossible fork in the ordinary proof. That clarification was independently requested by the [ordinary reader](common-name.md) and incorporated in [the revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/f7bc19d407ca4b0d8035accf08beaf289847983b/notes/2026-12-13-common-name.md). The Lean source is unchanged since the review.

The reader confirmed the theorem is about weak paths only and gives no effective procedure for finding the chosen name or reduct. No outstanding dissent.
