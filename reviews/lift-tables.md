# Checking the finite constructions for recursive calls

13 December 2026 · [issue 117](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/117) · [reviewed revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/051143b060b80dd24e90384835d46f7c59301f79/notes/2026-12-13-lift-tables.md)

The independent reader found no counterexample to either direction. They checked the two transitions from equal positive counts, the asymmetric cases with just one remaining count, and the final split. They traced both probe choices when a variable head and the last argument must be marked differently. They also checked that a call keeps all its extra arguments and that the parity example covers a fork against Ω by comparing its left child with M.

The verdict was conditional on clarifying the universe and the effective construction.

* The opening now extends both predicates by false outside the input alphabet with two variables. The extra state is absorbing. The global predicates of [Two.Blocks](../formal/FrontierResearch/Two.lean#L135) are thus still available.
* Sections 4 and 5 give the components of the new finite states, the transition on each application, initialization and predicate tests. In particular the right argument of R s is stored before any extra copies of P are counted. The construction asserts existence of a computable finite table, without a complexity or implementation claim.
* Section 1 now uses reflexivity only for P and R, both closed. D also proves all open identities by structural induction from variables and closed atoms, but the stronger statement is unnecessary.

This was a static mathematical review. The scope concerns finite certificates for two given recursive heads. It supplies no general coverage result.
