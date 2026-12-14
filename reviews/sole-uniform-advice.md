# Review of one bounded advice count

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-advice-route.md) · base `6c60bac9ef5f4c9eb698e7acfef506f01de0e09c`

## What changed

The [preceding result](../notes/2026-12-14-sole-uniform-per-letter.md)
used an unknown onset and maximum
on the ground, then a bounded unary
count. Here the ground questions
themselves are fixed symbolic questions
with uniformly enumerable positive
answers. This removes the onset and
leaves only one bounded count for
both steps.

The scope is P x y=x (y x V₂ … V_d)
for d≥3, including every positive tie.
There is no change to the products
or to [C121](../research/claims/C121.md).
Hashes below are SHA-256 of files
read by separate reviewers.

## Ordinary proofs

* [Ground replacement](../notes/2026-12-14-sole-uniform-ground-prune.md)
  `accbbd4fc3bb7335d678b5824df94e6185b1b286d2fbbcfdeae0769f0f0aa33b`.
  One reader checked §§1 and 4.
  **PASS** conditional on §§2–3, the
  positive restriction and the stack
  lifting lemma. Increasing s covers
  all ordinary K in a fixed symbolic
  proof. A mixed high K has first
  index through h or above a. Reductions
  in a pure subterm cannot change the
  surrounding sorts or prefix counts.
  A second reader checked §§2–3. **PASS
  with wording correction**. At a raw
  start a zero occurs by offset d−1.
  It can occur earlier, for example
  at V_d=x. Corrected this wording.
  The bound on p uses only the upper
  bound. The final hash is
  `d92148bd0a9e5adea17c10ee96608b699f6a038f9367f792ecc537fc6bf7d10a`.
  The last E exclusions, negative
  shifts, surviving U₀ or Q and
  smaller common reducts were checked
  separately from the specialization.
* [Advice](../notes/2026-12-14-sole-uniform-advice.md)
  `5bda3dc9b772c97832c326ef3d36dd6887881f4fac653c8156eba216aa1191d6`.
  A third reader checked the use of
  the two lists conditional on the
  ground lemma. **PASS**. The ground
  boundary separates by the second
  starts. At a surviving unary name
  the projections are available since
  all unary equations are still active
  in this step. The finite box and
  persistence of the unary answers give
  one common restriction on each pair.
  Incomplete counts give sound halting
  tests. Retaining first witnesses
  bounds changes globally on the letter.

## Checked evidence

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformAdvice.lean
python3 experiments/sole_uniform/advice.py
```

The [Lean file](../notes/SoleUniformAdvice.lean)
at `f94bddee475eb34208247dcfb4365c59b3846c9d8b6a258fa9288292457bcc31`
printed empty axiom sets for all four
theorems. No explicit imports or holes.
`conflict` derives the contradiction
from aligned observations and the two
alternatives at the last positive delay.
It assumes the observation formulas
and alignment. `changes` bounds strict
changes of procedures along arbitrary
increasing samples. `stabilize` transfers
a maximal count to every input at once.
`maximum` uses an explicit case split
hypothesis about attaining each count.
The latter is classical in the ordinary
argument and carries no algorithm here.
The count, the procedures, monotonicity,
invariance at unchanged counts, soundness
and completeness at a maximal count
are supplied in the ordinary proof.

[Python 3.12.4](../experiments/sole_uniform/advice.py)
at `75912a8c22d5ad32b6a549a215e65c23c830c4230fcb8754b8d18147285a4eae`
gave [output](../results/sole-uniform-advice.json)
`f2db028e51fe2c255fa72ef00c4fccdd758ebce17995a88fe5c217d366c17c4c`.
See [bounds, counts and inconclusive
trial](../experiments/sole_uniform/README.md#ground-support-and-the-last-positive-delay).
The experiment checks actual projections
and the literal support inequality.
It uses the earlier multiplication code.
Static reading of both sources and
outputs by the third reviewer **PASS**,
including the limitations on N,p and t.
No independent build or rerun.

## Remaining question

Can the success set be replaced by a
computable sufficient subset, for instance
by lowering a proof ceiling at the same
time as the large index? Bounded changes
alone give no effective stopping rule.
The [general problem](../research/questions/Q005.md)
remains **open**.
