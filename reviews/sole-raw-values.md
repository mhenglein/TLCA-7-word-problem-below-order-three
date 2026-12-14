# Independent mathematical reading of the stack equations

14 December 2026 · [issue 353](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/353) · [reviewed source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/ea8c7bf15ffe2fb81dd2864773835ae718875b66/notes/2026-12-14-sole-raw-values.md)

A separate read-only Codex reader started with [TLCA 7](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html), then reconstructed the reduction. The verdict was PASS for the stated family. The reader independently counted 2, 2, 5, 16, 71, 347 and 1,749 passing trees at sizes one to seven. The reader also checked totality, the single prefix in the definition of W and marker weights for single tails through seven leaves and a bounded sample of longer lists. These checks supplement the argument.

The [revised proof](../notes/2026-12-14-sole-raw-values.md) addresses the reader's points.

* Only a positive stack times a stack introduces a marker. The assertion about no new markers is restricted to products involving D.
* The two orders of mixed products use mutual induction. At a given index evaluate the stack on the left first.
* Each tail is a separate computation. The spine after y x x is in D. For y=n₀ it still has a prefix until the first tail is applied.
* The oriented rules are strongly confluent even if an equation refers to itself. A common forward reduct uses only retained equations by induction on each path.
* In the finite model, stack constants and the prefix constructor on D have different roles. Explicit sorts and default elements keep these roles separate.

The case y=n₀ is why the spine need not be rigid immediately after y x x. No other objection remains. This reading covers the ordinary argument for [C123](../research/claims/C123.md), not an implementation or a decision for every binary letter.
