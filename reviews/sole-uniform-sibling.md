# Review of the sibling and left period arguments

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-sibling-route.md) · base `046b6b86bd8221f6a9395c88b5bee6576f35297a`

[Result](../notes/2026-12-14-sole-uniform-sibling.md)
`da8e2cff034fde05a9fb276a60419dfeb773406aa774bf6882f94a9c9729de89`.
**Ordinary proofs** of sufficient
tests for the same unrestricted
comparison as in [the address
argument](sole-uniform-address.md).
They use its last-visit bound and
joint deletion, and therefore its
earlier dependencies including
C121. The new steps are outside
Lean.

## Independent readings

* [Distance](../notes/2026-12-14-sole-uniform-sibling-distance.md)
  `71d9e067a8d0725082a380e80a1059045a745bf47e8b735716c0840a3e841cf4`
  **PASS** on the combined budget,
  inactive high names on bare
  parameters and the exceptional
  second count of a two-layer
  product.
* [Words](../notes/2026-12-14-sole-uniform-sibling-words.md)
  `958a5671e9a1f3c0e71680ca3490b1ea954c2e666d5344c650dfc736c5dbaeb0`
  **PASS** on restarting at a
  last hit with old parameter,
  inherited costs on a minimum
  path and the two residue splits.
  The effective cutoff requires
  success on every final class.
* [Periods](../notes/2026-12-14-sole-uniform-sibling-period.md)
  `50c50bd38af9e6d3728dc2d5004c1affdeb881600968725e01fd4f01bdea7a20`
  **PASS** on both period arguments,
  parameter recovery at the free
  endpoint, the high prefix with
  two right choices and the
  equal-right-count extension.
* [Slots](../notes/2026-12-14-sole-uniform-sibling-slots.md)
  `072f9c9298a77ea1d8505cb62297cc1041afc1865f3e68780f0865fa1a08ecd7`
  **PASS** on both block choices
  under the stated exclusions.
  With an arbitrary y-headed first
  slot, earlier hits cannot hide
  a D in the last parameter. A
  return through that parameter
  would put the high observation
  on an eventually low left orbit.

## Computation

[Commands and bounds](../experiments/sole_uniform/README.md#siblings-on-a-minimum-word),
[output](../results/sole-uniform-sibling.json)
`3bbe5d8ab591cb4c4d80506ed2d54d54714b54089ae4f2195e38f305370156a5`.
**PASS** on 9,072 separate delay
comparisons and both versions of
the decorations in the 84 examples.
The methods share the single product
costs. The initial expectation that
all 168 trials would need a sibling
test failed at V₁=y x,V₂=y. Then
the spine already has (y (y x)) y.
The script now records those eight
successes of the plain address
test. Shapes alone settle another
132, distances six more, leaving
five ground and 17 unary trials.
The four additional unary cases
from [the earlier variants](sole-uniform-pair.md)
all separate by distance, with the
uniform proof in part 4.

A separate reading checked the
program, digests and counts.
These are bounded controls only.
No stabilization or word decision
is inferred from them. Clean
reproduction **NOT RUN**.

The general problem remains
**open**. Can one recognize a
high delay even with the first
slot (x x) (x x) in the final
example?
