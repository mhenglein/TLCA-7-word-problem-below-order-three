# Review of two right choices

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-wrap-route.md) · base `e2608868e56c7c16160fc9a265a6ed1f5648daf4`

[Theorem](../notes/2026-12-14-sole-uniform-wrap.md)
`9fe89ff91041cc14e869746af30062002f2c55e95150cc4b33a620173db451c2`.
This is an ordinary sufficient test
with the [hidden-slot decision](sole-uniform-final-y.md)
and its [two-bound dependencies](sole-uniform-spaced.md).
Both words can diverge.

## Proof review

* [Paths](../notes/2026-12-14-sole-uniform-wrap-paths.md)
  `8fa614ca63cfe1b18950f3f0ef6358ad5dadcd535ea5e646521e8cf70843f8c2`.
  Independent static review
  **PASS**. Entering B costs
  an extra left choice. The
  old return bound di+h needs
  a further h inside a delay.
  The height bound 3h covers
  both this and the longer
  right walks.
* [Marks](../notes/2026-12-14-sole-uniform-wrap-marks.md).
  Two independent readers
  confirmed the need to check
  early returns to an arbitrary
  parameter. A high count on
  the second F need not come
  from a slot count. At level
  zero a literal x gives the
  parameter. The opposed jumps
  check this case. A literal y
  requires the complementary
  slot. Dropping (2) fails even
  at the first product of the
  last layer.
  At `e320bb94a9e6d6d0dc25a03a198b0321430acb28c345e8d976225fe59b0a18ee`
  the ground first product
  needed stripping. The resulting
  H_j has rigid F child. Allow
  also a low Q and specify s=r
  in the example. Rechecked at
  `458235bed62a1bca9384ccd8129478e39da84e51fdc7e5cb9b50e305ab7b86f0`
  **PASS** on those repairs.
  A further scope correction
  restricts the G exclusion
  to the original proper
  positions and bounded plain
  stripped end. The entire list
  can already equal G_j. Clarified
  that the mark opens to J(v,v).
  Final version
  `1668e3a0697dfc93b1cf0cdd057cf248221e7ed957ac9be72fd046f20404ac85`.
  Independent readback of these
  corrections and theorem **PASS**.
* [Retention](../notes/2026-12-14-sole-uniform-wrap-retention.md)
  `5d7d62ae371884a0d8842c3f64155b72d6b5bc86befd7b191937050aa94e21f5`.
  Independent static review
  **PASS** on high U disjointness,
  literal subreducts after 2N
  choices and recomputing both
  scales at 3h.

## Collision

[Lean](../notes/SoleUniformWrap.lean)
`9c6434a077dcdda84d5b29c17d8b344f5733aba89d8686598075ea080f74b055`.
`lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformWrap.lean`
**PASS**. Empty axiom reports
for coreRigid, layerRigid,
twoRights, four and rigidList.
Only propext and Quot.sound
for collision. Independent
static review **PASS**.

Use app for product, square
for the designated square,
u,v for the arbitrary middle
slot evaluations. The hypothesis
third uses rigidity after three
applications, sq the ordinary
square on a rigid input. L,F
can be extended arbitrarily
off the required applications.
Use ordinary exposures in the
respective tests. The end
core(x,y) is rigid. After an
arbitrary list l and one last
layer the opening layer(x,y)
recurs after 5|l|+4 left choices.
twoRights holds at the same time.
Interpretation of the product
laws, admissibility of the
symbolic ends and the decision
are ordinary.

## Bounded evidence

[Protocol](../experiments/sole_uniform/README.md#two-right-choices)
· [source](../experiments/sole_uniform/wrap.py)
`d8588baaa2bbc792d7e404cf23d6fbe93ed71f0ee9a5f4150c3a83ac724cc8d2`
· [output](../results/sole-uniform-wrap.json)
`e37e45099f7463c796eb52a45f7f6ca05a5e5df7ec0dbcc24f657aeb82ed51b3`.
Independent static review
**PASS**. 396 unpaired letters
tied in both tables, including
108 with no leaf slot. 19,008
ends and 6,768 readouts passed.
438,372 positions checked to
depth six. On synthetic competing
layers 39,096 positions differed
by FF, 4,536 more by an earlier
slot test and the remaining 432
by the parameter test. The six
paired letters also tied twice.
36 literal collisions each in
ground, unary and low U tests,
counting both presentations.
The finite indices do not verify
the asymptotic bounds. On 15 December a clean integration checkout reproduced the JSON exactly with Python 3.12. The standalone Lean file also passed with warnings treated as errors.

The unrestricted question is
**open**. At a collision can
one lower the repeated mark
as a whole without requiring
a small representative for its
hidden parameter?
