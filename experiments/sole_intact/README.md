# Controls for a repeated boundary mark

15 December 2026 · [proof](../../notes/2026-12-15-sole-intact.md) · [recorded run](../../results/sole-intact.json)

From a checkout with Python 3.12.4 run

```sh
python3.12 experiments/sole_intact/check.py | cmp - results/sole-intact.json
python3.12 experiments/sole_uniform/wrap.py | cmp - results/sole-uniform-wrap.json
```

The second command independently replays the previous controls.
The first prints the Python version, SHA-256 values for its
source and the imported local files, and counts. No external
packages, seed or timeout. Only the version field should differ
on other compatible Python patch releases.

## What the counts measure

Use two product presentations from the original controls.
[Whole products](../sole_uniform/layer.py) build the list of
layers directly and [named products](../sole_uniform/second_run.py)
delay it behind names. They share the interned syntax and the
body traversal. Distinct presentations are counted separately.
Equality by object identity below is literal DAG equality.
The proofs in the notes address equality modulo the rules.

* The six original squares, the [square with free heads](../../notes/2026-12-15-sole-intact-square.md)
  and 26 further examples have t<l and literal V_t=V_l=y.
  The code chooses the first t slots from y-only trees,
  builds the prefix W through l ending in y, then puts a copy
  of each of the first t−1 slots with W substituted for y,
  followed by W. The resulting layer evaluated on n₀,b equals
  P_t on the rigid end W*(n₀,b). All 33 pass tests 1 and 2
  and tie in both first-return tables.
* The same construction at t=l=4,5,6 with two choices
  for V₁ gives six auxiliary y-only examples.
  They are outside hypothesis 2. They test literal middle
  collisions independent of whether one is possible under
  the theorem's hypotheses.
* Use lengths 4,11,23 and their predecessors, high index
  length+36, both stages, both presentations. Check the
  mark and the exact end in each case. The 33 paired letters
  give 792 earlier right choices, and the six auxiliary
  letters give 144 middle hits. There are 468 further hits
  on the directly evaluated U₀ opening. For each unary
  paired example check every q from 1 through d as a split
  point on the path to the first marked action (3,432 checks). These checks use indices below some
  asymptotic bounds. They do not test the jump inequality.
  The 312 divergent pairs count both signs from the square
  note on all 39 letters, with repetitions across the two
  stages and presentations. These are checks of one opening
  and two counts. Divergence follows separately from C048.
* At the stronger square check the free head at i and i−1
  for i=32,67,119 in each stage. Only the named presentation
  has inactive heads. Its other boundary uses the earlier
  offset convention. The test queries only the E or U
  boundary. The absence of **any** small representative is
  proved by unmarked closure in the square note.
* The 92 eight-slot letters use every first slot T containing
  x with two to four leaves. Take V₂=x, V₃ the paired block
  of exponent two, V₄=y and W the prefix through V₄.
  Use T(y,W), y, y, W as the remaining slots. Both positions
  of the proposed middle comparison give the same W value
  on four left choices and on the first right choice.
  Three left choices and one right on both sides compare
  V₁ against V₅ and give the first x test. For p=4,13
  and j=p+2 height(A)+10 it splits every case in both presentations and stages (736 comparisons).
  At a raw in the residual operand check an actual further
  observation. On ground V₂ distinguishes n₀ from the
  positive suffix. In the unary case the low action has
  inert left child while the suffix still exposes J.

A failing assertion is a failed control. A bounded run
without a distinguishing observation could not certify
inequality. No case here runs a complete decision algorithm
or supplies a bound on the size of an equality proof.
