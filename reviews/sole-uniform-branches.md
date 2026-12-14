# Review of observations inside application trees

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-branches-route.md) · base `3d7f425847e6d60a43a185b152d2416d585c2137`

[The decision](../notes/2026-12-14-sole-uniform-branches.md)
can now use observations on multiple
branches, including letters with
no direct leaf argument after y.
The tests suffice. They give no
answer on failure. The full proof
is ordinary, using the unchanged
[Lean prefix calculation](sole-uniform-overlap.md#lean)
with arbitrary right subtrees.

## Independent readings

* [Paths and rank](../notes/2026-12-14-sole-uniform-branches-paths.md)
  SHA-256 `ab42ba228b3a03ad52d3bd75acabf3fac1b2cec3dc5e6842aabbaa318ed4db4b`
  **PASS**. A switch at v needs the
  overlap condition on the proper
  prefixes of Q as well as vQ. It
  is imposed separately. The old
  presentation at an interrupted
  proof suffices to restart the
  literal search.
* [Family](../notes/2026-12-14-sole-uniform-branches-family.md)
  `329f4a76a39fe911bff353510a76dd9b39cf4cd1489acf59e65bd9a579372b31`
  **PASS** on the construction,
  including a=0 and prefixes of
  only left steps. Arbitrary extra
  arguments can add observations,
  so the minimum right count uses
  the specified fillers. A third
  reader checked the addition of
  §3 at `f1ff44ef5be55bf326d57a1eaf59e8b765ec2af6c79f6fc06cf71ab35e92d18e`,
  **PASS** on both equal increases
  for both kinds of input. The two
  zero operators make the level j+2
  and the following application creates
  an index j+1. The other slots and
  the spine do not exceed this.
* [Cutoff](../notes/2026-12-14-sole-uniform-branches-cut.md)
  `b18f68a2258b485421c4e8ba06d29cd6dac256964f284d67914352e9564592ce`
  **PASS** assuming part 1. The
  parameter can have ambient special
  symbols. The literal paths supply
  the terms required in recognition
  and rank transfer. Clarified the
  distinction between an actual
  surviving B in a common reduct
  and an opened layer retaining
  the y path. Final digest
  `4816709c4ca43a31eba2069049359f420f3233dfedc6961840571574c60ff320`.

## Compact controls

See [commands and limits](../experiments/sole_uniform/README.md#branch-observations-with-no-direct-leaf).
Both runs used Python 3.12.4. The
[placement program](../experiments/sole_uniform/branches.py)
`aa49e667b2bb6026b1d27009d77d9460f39f14981f74cff82d7c5a914f5be032`
gave [output](../results/sole-uniform-branches.json)
`6a8c10dfecf1ed052d16f9ec13b0ba58e756e71b7e4fb3c77106c9fdc2884a54`.
It checks four particular trees by
recomputing visibility and finding
the auxiliary paths without the
construction data. This also checks
the literal observations against
the products before and after
specialization. Each primary pair
fails the same test after a suitable
single deletion of another leaf.

These first fillers have no mixed
bottoms, so by themselves they do
not test the growth issue. The
[growth program](../experiments/sole_uniform/branch_growth.py)
`a7e87679f2795123219e8f62d814562d4f2c49fdc8e1fffe5bfa62a4b87fdde0`
changes only the initial filler.
The [result](../results/sole-uniform-branch-growth.json)
`fb71fd044f2093b0e32ffd6a7b9589edd706c2f7554791210758ec9b21e26300`
has all 32 rises equal to one.
The reader checked helper digests
and counts for both programs. No
fresh reproduction is claimed.

The general [one-letter question](../research/questions/Q005.md)
remains **open**. Can fewer visible
occurrences suffice for the same
argument?
