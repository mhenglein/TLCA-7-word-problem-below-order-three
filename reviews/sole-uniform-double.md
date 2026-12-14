# Review of the equal periodic cores

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-double-route.md) · base `450c1a4152eef906af9953b3272f026f2450f94a`

[Result](../notes/2026-12-14-sole-uniform-double.md)
by ordinary proof. This supplies a
missing periodic case in the union
of the all-equal and all-unlike
tests. The new reason for checking
inner applications occurs already
with V=x ((x x) y). One cannot
generally replace every internal
stream application by a free label.

## Separate readings

Three static reviews covered the
following files at the stated SHA-256
digests. The two case arguments were
read by researchers independent of
their respective constructions.

* [Common definitions](../notes/2026-12-14-sole-uniform-double-basic.md)
  `faaf298aafdbd11fd357f8c50a505a524c651e6711550baf428f763140d14be1`
  **PASS** for the E and S rules,
  direct parameter projection, tag
  translation, marking and both
  implications given the case lemmas.
  On the y diagonal the phase need
  not change. Two distinct L labels
  suffice to exclude a one-phase
  marked return through J.
* [y case](../notes/2026-12-14-sole-uniform-double-y.md)
  `883b150e4b9776e6249d1b91f127153f74d1c582afa6faa4e03e347763669872`
  and [all y](../notes/2026-12-14-sole-uniform-double-pure.md)
  `2fe9fcc9a317250de3847086eb034716c8ae97102bfa9b6b954d59a882244ef3`
  **PASS** on the product order,
  finite closure, marked returns and
  the all-y search. In particular D₁
  has a finite right path through
  G²(n₁)≈G(σ K₁). A continuing
  ground path eventually meets
  this obstruction or its analogue.
* [x case](../notes/2026-12-14-sole-uniform-double-x.md)
  `74c208d29c97fcf7162fdbe0042c17cbfd4048542d7ce48f8187a46f0ca8b070`
  **PASS** on the corrected application,
  its one independent test, all three
  orders of the candidate counts,
  closure and product checks. Added
  the requested explicit ordinary
  operator on n₀ in §4. The core is
  rigid and later operations have
  ordinary operands. This includes
  D_j acting on n₀. Final digest
  `c30854b3f36f0f1bde8ccd720a233a4e53ac0f304da1f2f1ff1c87c6766cfe5a`.

## Controls

The [run description](../experiments/sole_uniform/README.md#periodic-cores-with-equal-leaves)
and [output](../results/sole-uniform-double.json)
`e8374727fed64c23fc29a93912ee9d40b954cbcd181ed4db5be9709300861af0`
give all limits, program digests
and the Python version. Direct
chain application agreed with the
template in all 7,191 comparisons.
The 93 forced corrections all gave
a mismatch without the correction.
The sample includes 252 all-y right
paths with positive count and 2,397
successive deletions. No comparison
exhausted a limit. No test of stack
products by this program, Lean proof
of these new cases or clean reproduction
is claimed.

The general question is **open**.
The next test at one slot is a
mixture with a repeated bottom
and a growing index, for example
V=(x x) (x y).
