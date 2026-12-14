# Review of the comparison by shortest addresses

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-address-route.md) · base `3923e7c09acce5e29037c70e3329b2643acce569`

[Result](../notes/2026-12-14-sole-uniform-address.md)
`dbeee05a80081096dcab56f0442886a3989f4e4324aee9e9c97c4be0909535cf`.
This extends the first-return
procedure to some tied passes.
The applications to actual rules
and βη are ordinary mathematics,
depending on the [previous proof](sole-uniform-exits.md).

## Independent reading

* [Part 1](../notes/2026-12-14-sole-uniform-address-paths.md)
  `fc1874d3e3e4efa733ea479c0e5d88b7aec323ea100e9f14952ec8ada4dce704`.
  **PASS** on the minimum list,
  including prefix stripping, the
  outside actions, access through
  active unary names and the affine
  comparisons.
* [Part 2](../notes/2026-12-14-sole-uniform-address-transport.md)
  `fdfd02260a84f19342d6ebae15d9d4a32e2cfd88e6b1c27ca786ddaee0ec3d6c`.
  A second reader gave **PASS** on
  §1. The bound resets on entering
  the parameter and applies also to
  a partial left run. A third reader
  checked §§2–4. **PASS with one
  clarification.** When a common
  reduct retains a named root, use
  its argument comparison directly,
  even for active names. This is now
  explicit. Final reading **PASS**
  at `54cf506ace6a948c962e18fb278f4fc617d451f5e85228f0782e08ff7b8c95eb`,
  including the examples in the
  result and the following interface.

Review digests above reflect
removal of a final blank line in
part 2 and the result after reading.

## Formal step

Run `lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformAddress.lean`.
[Source](../notes/SoleUniformAddress.lean)
`29a0115c11540e376eca77c50a4e88e849473a618781df1e08e35008db3b1b83`.
**PASS**. The axiom reports for
atRoot, equalCost, replacePath and
factor give only propext and
Quot.sound. The final proof uses
explicit order comparisons to
avoid Classical.choice.

The direct languages are fixed for
the two traces. Every hit permits
each direct continuation. A direct
word on a starting hit has no
noninitial hit along it. Each
target word in budget has a hit
with direct suffix, and the hit
label at a position is unique.
Assuming these properties and
transport of target observations,
factor forces the more expensive
minimum set to be covered by whole
nonempty left translates of the
other minimum set. These are the
hypotheses and conclusion of part
2 §3 at unequal costs. atRoot and
equalCost give the needed minimum
transport in the other cases. The
proofs of the hypotheses in this
presentation and joint deletion
are outside Lean.

## Finite checks and limitations

See [command and bounds](../experiments/sole_uniform/README.md#addresses-of-the-shared-target).
[Result](../results/sole-uniform-address.json)
`5ea7bf6b3e0ed861c996242b872d1417a3c2054283f8ddbcc2e7a0d326f35380`.
**PASS** on 5,528 sets, including
a separate reading of the script
and counts. The 19 ties in the
earlier sample all pass both tests.
Permuting and regrouping gives
71 inconclusive trials out of 672.
The two finite calculations share
the short counts and discard
copies off the prescribed spines.
The proof justifies that omission.
Neither stabilization nor the
parameter bound is inferred from
these samples. Clean reproduction
**NOT RUN**.

The general question remains
**open**. Can equality of siblings
exclude the apparent suffix match
in the four-slot example?
