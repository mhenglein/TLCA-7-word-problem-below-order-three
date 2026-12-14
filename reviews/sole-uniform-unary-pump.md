# Review of removing the last count

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-unary-pump-route.md) · base `8dc0a92a33d5b842b674fbb9c7e8bd335bc599f9`

## Result and prior work

The [decision](../notes/2026-12-14-sole-uniform-decision.md)
is uniform in P and the words for
P x y=x (y x V₂ … V_d), d≥3. Every
remaining argument is arbitrary. The
[ground proof](sole-uniform-ground-pump.md)
already gave a computable reduction.
In the [per-letter proof](sole-uniform-per-letter.md)
and the [one count proof](sole-uniform-advice.md),
one still had to supply a number of
positive answers about ordinary unary
symbols. This number is now unnecessary.
No algorithm for the exact number
is asserted. The earlier [per-letter
result on a narrower family](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/439)
is not used to infer uniformity.

In the new argument a proof at H+1
is moved into an auxiliary system.
The index of an ordinary name on
a symbolic argument can still be H+1
there. This is the reason for retaining
that ordinary ceiling while comparing
proof ranks. The new system only needs
one extra family. Every time a new
marker is tested the preceding family
occurs only inside the arbitrary opaque
parameter or on the opposing side.
A purported proof shifting **every**
ordinary opening directly would fail,
as the controls below also illustrate.

## Separate ordinary readings

All hashes are SHA-256. Each reader
checked the part indicated conditional
on the earlier results used there.

* [Part one](../notes/2026-12-14-sole-uniform-passive.md)
  at `e27a2aa29b5e44f6c265847694f310e9db10ba9e6c9968a12ae0efe313d672a8`.
  **PASS** on the extra syntax, the
  collapse, fixed-ceiling reflections
  and changing a literal J. Collapse
  supplies negative tests only. At a
  marked comparison a path of length
  one or d identifies the actual
  parameters at the comparison ceiling.
  Clarified the absolute bound for a
  mixed layer with a high symbol and
  the additive allowance on ordinary
  inputs. Indeed n₁ on σ^p z gives
  σU_p(z). Final hash
  `b6d4aec8a918d0f65b3741d246691967fe06e36df909f3928bb5de99d24cdb75`.
* [Part two](../notes/2026-12-14-sole-uniform-unary-rank.md)
  at `10ccd5c7537cabcb3ca4c999b0a6b95657f48be2e5d46291ba2d03306b09be1a`.
  **PASS** on the endpoint tests,
  the use of old equalities in
  restoring a surviving context, and
  preservation of the rank bound.
  Explicitly excluded free-name steps
  from the nonpure endpoint test.
  A W above both ceilings on a low
  parameter would fail the test with
  that change of convention. Free
  names are handled separately in §3.
  Final hash
  `c75c62ba187d9a1ca0a4444328f6a06004c1f79375972f4e14185d321d9d3915`.
* [Part three](../notes/2026-12-14-sole-uniform-unary-move.md)
  at `dbcbf773fdcb3cb71d54a59c4b6d6ea06953b8670aabaafcebe25c794de64e9b`.
  **PASS** on the order L,M,P and
  their uses at different ranks,
  including a smaller rank in the
  replacement system. The right-delay
  exclusion includes the first position.
  At a residual of U_{H+1} the last
  Z may be free at H, so use the
  literal body. A matching mark first
  gives equal parameters at H by the
  smaller proof. Clarified the ceiling
  in the exclusion of a free unary
  root. Final hash
  `72afc16ace8c6ca6622a5a5eb655ee60167f823531480506bee19b9de9c92dd9`.
* [Decision](../notes/2026-12-14-sole-uniform-decision.md)
  at `e62030304983168c3d5a068646524ea05380ea506aeaa4d7cc0140a3945da1fb`.
  **PASS** on the use of the two cuts
  with C121 and the finite comparison.
  At U₀,U₁ and U_j for j≥2 the last
  step uses J,Q₀,Z_{j−1} respectively.
  Clarified the default zero in the
  maximum S index when no S occurs.
  Final hash
  `9189aade2cefc97e71e02f6168f593de34bd8b979da0867d88fc50d29467bbd0`.

## Checked scope

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformUnaryPump.lean
python3 experiments/sole_uniform/unary_pump.py
```

The [Lean file](../notes/SoleUniformUnaryPump.lean)
at `a4bf658c99a5af5bf5d3dbad21fba5580cd30f838801245af8140ef2d1247eae`
prints empty axiom sets for all six
queried declarations. No explicit
imports or holes. A separate static
read of the declarations and log gave
**PASS** on the following scope.

* Use for α the disjoint union of
  pairs of old classes, including
  the choice of system. `cert x n`
  means rank **at most** n. `same`
  is equality at H. The symbolic
  pair and original pair need not
  live in the same system.
* `rankStep` and `ranked` check the
  rank estimate conditional on the
  classification in part two. A
  matching J exposure uses `fork`,
  including when a new opening is
  needed. Only the restored unary
  context, prefixes and active
  separate raw roots require the
  `Frame.keep` implication. At a
  delayed endpoint strict descent
  twice leaves room for the prefix
  and the raw step. At equal endpoints
  use old equality through both frames.
* `earlier`, `finish`, `unmarked`
  and `simultaneous` check the use
  of smaller obligations, including
  in another system. `clear` applies
  to bounded symbolic inputs, before
  using the one-sided step. `cover`
  applies after that step, including
  parameter recovery at two marks.
  The concrete cases defining `Lift`
  and `Band`, especially `advance` for
  M and the classification of a path
  endpoint, remain ordinary proofs.
  The finite plateau and iteration are
  covered abstractly in the [preceding
  review](sole-uniform-ground-pump.md).

The [Python 3.12.4 source](../experiments/sole_uniform/unary_pump.py)
`a25d27dab2038e07c47b1ae42e33e11cf7e5a5fb01da0173b5dc11b19025be2c`
gave [output](../results/sole-uniform-unary-pump.json)
`310ab4bb803b3ad187f03a660da4eba99a120f915f074f57d2e02826b1e1e379`.
The static reader checked the hashes
and coverage. **PASS**. The controls
include 364 raw exposure checks and
322 endpoint walks. The root tests
impose the ceiling, while the walk
checks endpoint formulas without
testing activation along the way.
See [limits and inputs](../experiments/sole_uniform/README.md#two-ceilings-in-unary-comparisons).
No independent reruns.

## Remaining problem

This proves an algorithm on paper
for the indicated input grammar.
It gives no practicality estimate or
kernel-checked decision on that grammar.
The [general one-letter question](../research/questions/Q005.md)
is **open**. At d=2 the innermost layer
of a long F can have a prefix, so its
last claimed complete block can fail.
Can the shorter run still give the
needed recognition?
