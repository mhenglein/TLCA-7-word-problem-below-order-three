# Review of the final-y decision

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `6f5a71686b4b24d1d3bc340e480c2277df1adeba` · [route](../notes/2026-12-14-sole-uniform-final-y-route.md)

[Theorem](../notes/2026-12-14-sole-uniform-final-y.md)
`eea086ebc6bde699beb366521425cd5366a9f7a56e78c4f0723d4e6318f14d45`
**PASS**, independent static review.
The absence of an eligible x
excludes the required y x in
the earlier first-return test.
For the remaining letters the
revised thresholds compose with
both cutoffs and the finite
support argument. The proof
imports [the two-bound result](sole-uniform-spaced.md)
at its stated ordinary scope.
It establishes a uniform
decision on d≥4 with final y.

## Proof review

Separate readings of the parts
linked from the theorem gave
the following results.

* [Preliminary route](../notes/2026-12-14-sole-uniform-rightmost-route.md).
  **PASS** on the consecutive-right
  extension at
  `f81dab068ecafae6d9bc7f0b45b49d9512d6aa9c6c41823d0ae1bf594170acd4`
  for the ground proof, including
  the extra p rights at U_p.
  Made the fresh alignment level
  explicit at
  `d251289ed8019cd65959de2edc25e1dec8263c3981df6094c7a8387bbebd0995`.
  Unary **PASS** at
  `3ba39b955ba6b92e009a91693179932a81db882dfdf85c3f8f3a9a25fc694bac`
  including a surviving S.
  The full proof uses the right
  walk bounds from these notes.
* Part 1 **PASS** on the simultaneous
  induction by path length. At
  length zero a layer is rigid.
  With enough spare layers the
  end cannot affect the available
  observations at one ceiling.
  `7ed6b7b9439512d34d9fb517266d91633fc091da935ab8a1ee9953ba8e576e94`
* Part 2 **PASS** on all shifts,
  the symbolic gap and the resets
  at K(1,j) and K(2,j).
  `a4f9d0b811817ea410df712df95621516e5149f46303221d26dd87e24558ffa4`
* Part 3 **PASS** on both path
  bounds, the slot readout, the
  distance dl+h to the parameter
  or second input, and the cost
  per jump.
  `c257a384831c2d4a1d6200fa263f926f2d33aa9338e777545c70b2a1767c18ab`
* Part 4 **PASS** on the two
  decreases inside a slot and
  the shorter exclusion on the
  same parameter.
  `42ff49369e621a0613368200943f52424029e48118ebfcdda6165c775de2dd32`
* Part 5 **PASS** on the proper
  parameter subreduct at S,
  the order of nonreturn before
  part 4 §3, and both scales
  including the lowered floor.
  No change to rank charges.
  `dcb2733217e53be45b2fde25685eb3b3a73872bdab9610570c6db327719bfcb4`

## Formal scope

[Lean](../notes/SoleUniformFinalY.lean)
`c345d142f61699efee09ffe1d86f04933144356fda1ded6c57006b0c51159854`
with
`lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformFinalY.lean`
**PASS**. Empty axiom report
on lowerSmall. Only propext on
pair, preserve, layerShield,
onlyInput and exactCost.
Independent semantic readback
**PASS**.

The code treats the rigid base
as opaque and a positive count
as a mark. A condition on the
target count alone would lose
control at an inserted layer
ending in another positive
count. Safe requires every
mark to cost at least b−1
and the target to cost at
least b. Initial implicit
argument errors were resolved
with explicit types and path
arguments.

For the application to part 3
cut off the long right list
after Q complete layers with
rigid second inputs. Its
remaining end is opaque. A
path of length through Q
cannot pass through that end,
since each outer opening costs
at least one choice. A path
avoiding s likewise does not
enter the opaque base. For
each slot at level i the
finite tree is obtained by
induction on i then slot size.
A literal x acting on an
operand inserts only layers
of levels below i. At a rigid
second input their spines
use the slot hypotheses
lower at ρ and the final y
gives wrap. At an innermost
positive input the right child
is the mark itself. Use lastMark
with any finite left truncation
containing the path in question.
At zero use the opaque base.
These steps also account for
a square by its J exposure.
All observed positive counts
in that finite tree come from
the same base unless the path
entered an opaque term. This
connection, recovering the
actual base, the size argument
and the decision are ordinary
proofs. The formal conclusion
only concerns the paths and
counts in the displayed syntax.

## Bounded evidence

[Protocol](../experiments/sole_uniform/README.md#hidden-occurrences-with-final-y)
· [source](../experiments/sole_uniform/final_y.py)
`f0e1d6818f12ab568183677934b162963b5ece03108a283eb104de4888e1ce6b`
· [output](../results/sole-uniform-final-y.json)
`dc09d1da49cbd3dd44ebdebbc5469209b1b4cc57d6432878c8d03dc33afeb4da`.
**PASS** and independent static
readback **PASS** on 145 letters
including 10 double ties. There
were 1,620 selected paths per
pass, 7,560 slot probes, 326,668
positions explored at depth
through six after slot entry.
The largest minimum left cost
was five. The longest selected
inside path had length 24.
This tests the observations only.
Clean reproduction **NOT RUN**.

The general problem remains
**open**. What happens to the
end of the list at three slots?
