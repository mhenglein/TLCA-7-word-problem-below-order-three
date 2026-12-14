# Review of the joint address condition

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-pair-route.md) · base `8095205ff2b52d81d7f0a720ff28df2b2a7829fb`

**Ordinary theorem.** The [joint
test](../notes/2026-12-14-sole-uniform-pair.md)
`c104820ce14ecc21f25b1c7ee6777a4133f0d995c4de195a723308152b5f069e`
extends the [address proof](sole-uniform-address.md)
to both missing symbols. In particular
it covers the four-slot example
left there. The previous decision
is unchanged on its own domain.

## Independent readings

Three readers checked separate
parts, with the following SHA-256
revisions.

* [Part 1](../notes/2026-12-14-sole-uniform-pair-prefix.md)
  `5763fc324cf33dd3e7d025cbe4e97fafbdf6357fe22d01bea8d3e9bde126e3f9`
  **PASS** on old arguments,
  cross transport and the enlarged
  right budget. Clarified that
  failure of the cost condition
  needs an effective threshold,
  giving `fc70fc5dbc56bcee07d2c723f2ff3d49a57d4e6c67a25debf3a913d56d13f34e`.
* [Part 2](../notes/2026-12-14-sole-uniform-pair-unary.md)
  `c150c8f58f28e3292bc5da096d3f9b5cf4681fa982bc35cf200798c54db8e3c3`
  **PASS** on the affine lists and
  number of choices. Every selected
  continuation at a positive stack
  preserves score.
* [Part 3](../notes/2026-12-14-sole-uniform-pair-ground.md)
  `8267d36b2c12dacb2b5d06875ae0707570a2a9ed741d7aa5a404d98280e11cea`
  **PASS** on positive mixed cycles,
  inlining, forced descent and
  cancellation of an entire suffix
  language with fixed length at
  each stage. **PASS** on the
  summary and the last example.

## All four-block arrangements

[Proof](../notes/2026-12-14-sole-uniform-pair-blocks.md)
`9dbccac67fccfd0f2811e15d9471c3130c60db70807bfa59fd8b382dedf1e8f5`
and [Lean source](../notes/SoleUniformPair.lean)
`0b4ac3cafe667eb2b41e4c4497545ca2d5aa5f4ead7bd8433985d1258c535f59`.
Run `lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformPair.lean`.
**PASS**, using kernel reduction.
The four theorems firstE, firstT,
secondE and secondT report only
propext. Independent reading
**PASS** on all 24 orders, 14
bracketings and both passes. The
proof that the four blocks have
the prescribed counts and that
truncating preserves the two
necessary conditions is ordinary.

## Bounded controls

[Commands and inputs](../experiments/sole_uniform/README.md#using-both-columns)
and [output with versions and hashes](../results/sole-uniform-pair.json)
`485fe2dc54f4ba884c4d847125bab857516d5f8d31bf44f890d52ef4a66b3dfa`.
**PASS** including separate reading
of the finite calculations. Among
the previous inconclusive passes,
44 ground and 44 unary, the cost
differences always disagree at the
tested stage. Using right counts
and four final choices still leaves
eight of the 1,344 passes. Five
choices suffice throughout.

In the 98 additional cases 129
tables have ties. All 258 minimum
sets agreed with a larger graph
search. In 17 cases both ground
routes must use the long descent,
and cancelling it preserved the
outcome. The search shares the
assumed count conventions and
the simplification of operand spines.
No eventual conclusion relies on
the samples. Clean reproduction
**NOT RUN**.

The general problem is **open**.
At y,x,L(x,y),L(y,x) even the
common prefix test passes the
necessary conditions. Independent
reading suggests that one sibling
at the forced position separates
both passes. How far can that
comparison be generalized?
