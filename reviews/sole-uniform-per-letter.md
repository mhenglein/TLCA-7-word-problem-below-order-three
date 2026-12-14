# Review of the decision for each fixed letter with first slot x

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `dbd916e1bdbf80facbcd7d4d7ea10ad329eacee3` · [route](../notes/2026-12-14-sole-uniform-pump-route.md)

## Scope and independent readings

The ordinary assertion is
**for each** P x y=x (y x V₂ … V_d),
d≥3, there is an algorithm for the two
words, including two divergent inputs.
The fixed-letter restriction in [issue
439](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/439)
has a narrower hypothesis. The new
argument allows every remaining slot
and handles simultaneous growth at the
unary stage. The earlier [ground
reduction](../notes/2026-12-14-sole-uniform-retain.md)
is reused, including both of its
nonuniform integers. No proof that
these integers can be computed from
the syntax is available.

Three static readers checked successive
parts, each assuming the preceding
lemmas. The following hashes are SHA-256.

* [Recognition](../notes/2026-12-14-sole-uniform-recognize.md)
  at `95dffadce8f09fdd521bfffdeb82eb1eaa88bee586750faf0b8ba796b481dda4`.
  **PASS**. A jump within the U spine
  is also a jump from its root. Outside
  E_M this gives literal descent within
  d moves. A separate version for left
  steps and jumps allows the smaller
  threshold g. The argument of §3 was
  shortened following the reader's
  suggestion. Only a left walk before
  reaching the parameter matters for
  the high count. In particular the
  raw right child is rigid. Final hash
  `fc8c61f318f133ad97e2d0ba784c8182417f5d4b02143440f0dd7a856a18af6c`.
* [Changing the argument](../notes/2026-12-14-sole-uniform-prune.md)
  at `842878954381f658cc827a345597e12696b54660a3420941e6d84db4bf37d1c8`.
  **PASS** on the last layer, smallness
  bounds and proper subreducts. Specified
  the use of g rather than the larger B
  at the periodic trajectory test with
  2g<m≤6g. Final hash
  `f382a79bf880e7efb2892e114fb819252394a0476bbd23002b974e3bb6eb2a27`.
  This part and the preceding one arose
  from a separate investigation of the
  unary transport and trials to falsify
  recovery on foreign parameters.
* [Fixed-letter decision](../notes/2026-12-14-sole-uniform-per-letter.md)
  at `b9e9828d7e610009888f94f19f2ee0dd3e4246259fbb290288ac00aee6cd4cb4`.
  **PASS**. The one-prefix map preserves
  an explicit J at the two kinds of
  boundary root. The extra count is
  taken over all ground restrictions
  together. It is essential that the
  width w depends only on P, even though
  g and the lower bound on i can depend
  on c,b. The two parameters of a
  surviving unary comparison have an
  admissible pair of representatives or
  are already equal under retention.
  The finite comparison allows the
  longer path at U.

These results use equality by finite
common reducts. In particular an infinite
path never supplies a positive proof.
The larger system in the change-of-argument
step has all unary equations. The finite
cut is imposed only **after** obtaining
the positive proofs needed by the
transport argument.

## Checked scope

The first reader also checked these
sources and outputs statically. **PASS**
with the following concrete choice for
the Lean projections. No independent
build or rerun.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformPerLetter.lean
python3 experiments/sole_uniform/per_letter.py
```

The [Lean file](../notes/SoleUniformPerLetter.lean)
at `9f7990157f50e5d333516aea1c626a62524db3ef26ca3d4c5ac38b77999f861f`
had empty axiom dependencies for all
five printed declarations. No explicit
imports, new axioms or holes.

* Use classes of retained equality for
  α. Live classes are exposed J or
  positive nonstack prefixes. Repeat
  the child twice at a prefix. The
  abstract theorem does not constrain
  projections off live classes. **For
  the concrete Witness construction**
  at an inactive U,Z choose the children
  of its full opening, modulo retained
  equality. This is well-defined since
  a free unary name identifies its
  parameter up to retained equality.
  These children are needed in a common
  J reduct even when one or both actual
  roots have become inactive.
* `small` and `marked` on classes mean
  having the corresponding small or
  small marked representatives. A ready
  partner of a marked class in a full
  equality gives an explicit small J
  by assembling its two child
  representatives. It cannot be a
  prefix. This explains the premise of
  `Boundary.saved`. The alignment
  premise gives the paired path for
  two instances of the same symbol.
* `Along` allows the paired intermediate
  positions. `step` obtains the one-step
  alternatives. `endpoints` propagates
  along any surviving unary path. The
  `retention` and `small` theorems use
  induction on `Witness`. This witness
  describes the shape of an ordinary
  common reduct. At a surviving name
  its parameter witness is strictly
  below that root. A path is required
  only for live classes, so an actual
  free surviving name creates no path
  obligation. The concrete instance,
  production of witnesses, boundary
  hypotheses, finite decision and
  final βη assertion remain ordinary
  mathematics.

[Python 3.12.4](../experiments/sole_uniform/per_letter.py)
at `a4c591089539cc35f81d69f15f12a337ba63fa21a1ccad5f5cf615db68ae3b44`
gave [output](../results/sole-uniform-per-letter.json)
`67da3f4d02100265e37966500c9abca8c4dcda4de9662ea605535ca3d65a161e`.
See [counts and limits](../experiments/sole_uniform/README.md#moving-to-the-next-unary-index).
The first depth-limited check was
inconclusive. A finite proof traversal
handled the full sample without opening
any K. It checks substitution and paths
on small values. It does not compute any
of the three integers or establish the
asymptotic argument.

## Remaining problem

The [route](../notes/2026-12-14-sole-uniform-pump-route.md)
proposed decreasing both a cut and a
proof ceiling. A subproof whose two
terms have lost their dependence on the
marker might still need the larger
ceiling. Replacing one term by a retained
representative can increase the size of
its common reduct. Thus simple induction
on that size does not justify this
shift. Can the separate comparisons be
retained without presupposing the shift?
The [general one-letter question](../research/questions/Q005.md)
is **open**.
