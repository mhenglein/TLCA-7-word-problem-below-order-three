# Review of a single growing slot with both kinds of bottom pair

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-jumps-route.md) · base `c3bf241099e4068dcfb06ecd80e6a07f32c1e686`

[The decision](../notes/2026-12-14-sole-uniform-jumps.md)
is an ordinary proof, using C121
and the finite comparison with
longer left paths.

## Independent reading

* [Names and bounds](../notes/2026-12-14-sole-uniform-jumps-products.md)
  SHA-256 `1250a10dc7abc2842e0fc1a9706a2a23abbb95d32825aea4ce6a966175a05eea`
  **PASS**. The two relevant jumps
  are attained even inside a right
  branch. The ground bound permits
  arbitrary prefix counts.
* [Cuts](../notes/2026-12-14-sole-uniform-jumps-cut.md)
  `dee7ee261638e645bff7b2cc95c71b3f4d0c5f6a7dfe1242e2dde986c43714ec`
  **PASS**. The shortest argument
  permits nested occurrences of
  the same rule in the original
  parameter. Literal J paths give
  smaller common reducts. Made the
  exclusion of K(1,0) from the U
  root statement explicit. Final
  digest `42b75894d846fca16c8c949007c3c9dc28edd37d55d491d0736f9aba592e065f`.

The order matters. An unbounded
positive-index U could emit the
same R as the assigned rule, even
at U_{1,H+T}. The second bound
is imposed after restricting
ground and stack indices and
using forward closure on the other
prefix counts. Neither growth
direction is assumed to terminate.

## Checks and scope

[Path controls](../experiments/sole_uniform/README.md#one-slot-jumps-with-the-same-maximum)
gave [output](../results/sole-uniform-jumps.json)
`486fa267771004cfe0b329c71ab6219f4d700b37c960ed41360274d4f54b4bfb`
including source hashes and Python
version. Of the 1,323 letters, 604
have a larger jump off the first
branch. The two path calculations
agree on all 2,646 trials, with
8,244 maximal occurrences. The
15,876 stack equations check the
counts only. These finite checks
do not verify the whole comparison.
No new Lean result or clean reproduction
is claimed.

**Open.** Can a single slot allow both
the cores here and their variable
interchanges? A private symbol might
become reachable through either of
two boundary rules.
