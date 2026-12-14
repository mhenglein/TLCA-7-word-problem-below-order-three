# Two intermediate sets and either maximum

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-slices-route.md) · base `6c8046bfe739894ac00738d723baca9b5823338c`

## Ordinary proof

Two independent readers checked the
[argument](../notes/2026-12-14-sole-uniform-slices.md)
at SHA-256 `48dcba5eff2d7ba60fe43eaa919b7508cd76c6d7e91e3a118b06f1218cea4cfb`.

* **PASS** for the abstract and ground arguments.
  Each intermediate set omits its own target and
  requires closure at low roots only. The F slot
  through argument three must include the second
  product. A positive spine mark there at argument
  two has v=i−1. The proper positive K on the
  chosen continuation have first coordinate >1,
  second positive and minimum through h, so no
  positive stop can intervene. Both examples in
  §6 check out. Clarified that the representative
  to exclude has a different root symbol, with
  argument recovery a separate step.
* **PASS** for the unary application. Both mixed
  orientations reach U_v on the original parameter.
  The proof uses t−1 outer layers in H_t. At t=2
  the outer U₀ still costs d left choices. The
  enlarged right allowance covers all decrements.
  Instantiation in T gives membership in the
  required intermediate set. Recovery of parameters
  uses W. No assumption of bounded input arguments
  is needed beyond the given set restrictions.

Revised SHA-256 `6cb9d7e76ff118774a07f3761ff2d6c8740115265e1b108b9f4885d0b1087168`.
The reviews assume the previous product equations,
positive cut, entrance exclusions, right-turn
argument and finite-ceiling method.

## Lean scope

A third independent reader checked the standalone
[source](../notes/SoleUniformSlices.lean) at SHA-256
`5025c220aaef75ca9903fe98c10405b741b3d075ecb6442edf6fa11246200f06`
and the writer's log. **PASS** for the conditional
one-stage implication. Run from the repository root
with Lean v4.33.1.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformSlices.lean
```

The first draft used untyped implicit binders on
inductive constructors. After adding types all six
printed axiom sets were empty. No explicit imports,
new axioms or proof holes. This local proof is
outside the shared audit inventory.

* `transport` uses the next set and separation of
  later symbols. `drop` shortens at low roots.
  `atMostOne` uses strong induction on lengths.
  Paths may revisit current symbols. The
  `Access.uniform` hypothesis must cover **all**
  such paths from current roots in that side set.
* `other` gives separation of the opposite row
  against low terms in either side set under a
  proposed low match in the basic set. `blocked`
  uses the chosen routes, whose proper vertices
  must have low literal code. At an opposite-row
  match `Guard.intervene` only requires membership
  in some side set. At a same-row match `Guard.back`
  requires equality with the original start.
* `separate` gives equality of root codes. The
  assumptions include current-row distinctness
  throughout the wide set, projections on equals,
  and higher separation there. The theorem does
  not require distinct targets or strict inclusions.
  Parameter recovery, the concrete paths and
  domain checks, ceiling descent and rule deletion
  remain ordinary arguments.

The [controls](../experiments/sole_uniform/README.md#separate-intermediate-sets)
test literal supports and projection identities.
They do not prove the unbounded separation.
Can one detect a branch carrying both maxima
but distributing them differently from the
opposite row?
