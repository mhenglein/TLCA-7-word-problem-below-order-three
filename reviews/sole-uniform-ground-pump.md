# Review of the uniform ground cut

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-ground-pump-route.md) · base `0016f56ec4b9893d9c7bea87b2ab9e90c72b1bd9`

## Mathematical change

For d≥3 with first slot x, allowing
all remaining arguments, the [bounded
count argument](../notes/2026-12-14-sole-uniform-advice.md)
still used information from P on both
the ground and the unary sides. Here
one can compute the ground cut even
at simultaneous ties. The last step
uses an interval of 2w+1 consecutive
edges at each H. The location of an
inclusion (*) can vary with H. Computing
that location or measuring the width
of a plateau experimentally would not
justify an unbounded reduction.

The [earlier difficulty](sole-uniform-per-letter.md#remaining-problem)
was that changing representatives could
increase the size of a common reduct.
Working on old classes preserves proof
rank through such changes. A surviving
unary name can force a comparison only
part of the way down a stack. The
terminal Y keeps the required suffix
available. Rank strictly decreases on
left paths from unequal classes. The
proof avoids requiring it on right
paths at a surviving unary name.

## Independent readings

All hashes below are SHA-256.
The first ordinary proof is [lowering at
fixed H](../notes/2026-12-14-sole-uniform-lower.md),
read at `9578ecdf57936e0239d4307e6ccf9210a185da24eed8279bd396980bec76944a`.
The second is [lowering H as well](../notes/2026-12-14-sole-uniform-ground-pump.md),
read at `c9341df8e2ab71b21fed38c1d63f9e76dc5f3d4a1fdc412009d823c72e1fd58a`.

* One reader checked the first §§1–2,
  including the specialization under
  fixed stops, both comparisons and Y.
  **PASS**. Clarified that the active
  term in §2 is ΦR₀(b). The symbolic
  R₀ itself is free. Final hash
  `69f1bc26f359734cd54ba23b9d1abafde9a0be0e1bd75189213ce40ac654fca1`.
* A second reader checked the first
  §§3–4 and second §5 conditional on
  the first §§1–2 and L at the stated
  ranks. **PASS**. This includes the
  Q gap and the case t=N−1, the
  stronger raw assertion with unmarked
  opponent, and preservation of a
  literal J at an intermediate mark
  via extended (2) on each exposure
  child. No correction.
* A third reader checked the second
  §§1–4 and §§6–7 assuming part one
  and the stated step for M. **PASS**.
  The smaller-rank uses of P in L,
  rank decrease through aliases and
  order of choosing the interval were
  reviewed. Specified equal positive
  prefix counts in rule 2 before
  stripping. Final hash
  `2d7f7700496407da8873fe3e7cc240cab8f0077c090683b2991bdf2ff61bf5c4`.

This result uses the earlier ordinary
positive restriction, full stack
observations and ground replacement.
The newer use of the interval does
not need a maximal number of positive
proofs, the count enumeration, or the
two-column numerical separation tests.
It also does not assume the unary
decision. That is relevant only to
the fixed-letter consequence.

## Checks and scope

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformGroundPump.lean
python3 experiments/sole_uniform/ground_pump.py
```

The [Lean proof](../notes/SoleUniformGroundPump.lean)
`02bbf141b3bf24996309928e3d008160da27b6c7fe0a54e80feacce32ad8e523`
printed no axiom dependencies for all
six queried declarations. No explicit
imports or holes. Take classes for ≡
and their H+1 projections. Repeat
the stripped child at positive prefixes.
Use any fixed projections off the
applicable sorts. `shape` requires two
exposed rigid roots or matching positive
prefix counts, `link` the same literal
unary context of that length on the
two indicated parameters. `split` uses
excluded middle on class equality.
It is a proposition, with no algorithm
assumed.

* `children` and `walk` check the
  short-proof property at left choices,
  including through `Route`. Node rank
  in Lean permits any strict upper
  bound for both child ranks. This
  includes one plus their maximum.
* A ready class has a retained literal
  J with small children or positive
  prefixes on a small stripped term.
  A marked class has a retained mark
  representative. The ordinary M and
  (*) give `saved`. At these assumptions
  `retainStep` checks P, and `transport`
  checks the mutual rank induction.
  The concrete proof construction, L
  and M steps, classification and
  verification of the other hypotheses
  are external.
* `plateau` gives an equality of adjacent
  counts, using w in Lean for **2w** of
  the note. The application uses finite
  inclusion down the interval. `cutoff`
  descends arbitrarily many levels using
  the one-step implication. Production
  of the sets and this implication in
  concrete syntax remain ordinary.

The [Python 3.12.4 source](../experiments/sole_uniform/ground_pump.py)
`588199ad80cd4a2915379462c40d0dd0c6f80963965e23a810a0e6700b7349bb`
gave [output](../results/sole-uniform-ground-pump.json)
`3024faea570b3fb6121fd2db8f4e385d717d5b7cbeaf5a2bf85a25f28f98078e`.
See [counts and limits](../experiments/sole_uniform/README.md#a-ground-walk-with-one-layer-removed).
The third reader also checked both
sources and outputs statically. **PASS**
on conditional scope and concrete
readback. No independent reruns.

## Next question

Can the corresponding argument move
a boundary of U and Z simultaneously
with the unary ceiling? An ordinary
index can grow on a parameter still
containing the marker. Shifting the
marker alone leaves that index unchanged.
The uniform unary step at arbitrary
ties and the [general one-letter
question](../research/questions/Q005.md)
are **open**.
