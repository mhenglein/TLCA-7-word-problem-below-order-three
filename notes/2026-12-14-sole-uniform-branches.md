# Both inputs can be observed inside arguments

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-branches-route.md) · [review](../reviews/sole-uniform-branches.md)

**Ordinary theorem.** For P x y=x A,
A=y V₁ … V_d, the [finite path
test](2026-12-14-sole-uniform-branches-paths.md#1-a-finite-test)
suffices to decide untyped βη
conversion uniformly in the letter
on any pair of finite input trees,
including two divergent inputs.

The test uses paths where each
application exposes its actual
children in the value presentation.
They can turn right any number
of times. The [example family](2026-12-14-sole-uniform-branches-family.md)
has **no single-leaf argument**
after y. All visible inputs can
require at least any prescribed
number of right steps. And all
four layer indices can increase
equally, by one, under the four
large assignments. This is an
extension of [observations on
the initial left path](2026-12-14-sole-uniform-overlap.md).

## How to decide

Find a pair of primary paths
and the other paths of the test
by enumerating a finite tree.
On success use [the layer
algorithm](2026-12-14-sole-uniform-layer.md#decision)
with no change to its cutoff.

* Evaluate both words using the
  [ordinary layer products](2026-12-14-sole-uniform-layer-values.md#1-the-ordinary-syntax).
  Let m bound all their levels.
  Put h=height A, w=h+2 and
  H₀=max(m,w+h+9+(w+2))+4w+1.
* Use [the finite translation](2026-12-14-sole-uniform-layer-finite.md)
  through H₀+2h+1 and [the finite
  comparison](2026-12-14-sole-uniform-spines.md).
  Exactness for βη uses [C121](../research/claims/C121.md).
  A failed path test gives no
  answer by this theorem.

[Part 1](2026-12-14-sole-uniform-branches-paths.md)
recovers the inputs even if another
layer appears partway through the
comparison. [Part 2](2026-12-14-sole-uniform-branches-cut.md)
checks the cutoff, including any
change of path after a right step.
It uses the earlier [Lean calculation](SoleUniformOverlap.lean)
of where high prefixes come from.
The decision itself is on paper.

For a concrete witness use the 36
[listed addresses](../results/sole-uniform-branches.json)
in the first example, the two fillers
in §2 of the construction and the
change at the far left in §3.
This gives 275 leaves in A in
ten slots after y, with primary
addresses RR and LRR. The [four
growth checks](../results/sole-uniform-branch-growth.json)
give the equal rises at both
sampled indices. No claim of
minimal size is intended.

The [general problem](../research/questions/Q005.md)
is **open**. Can recovery work
without multiple occurrences of
the visible inputs?
