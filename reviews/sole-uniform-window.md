# Symbolic projections and the length of a shared branch

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `fec6533348f53dd9959dd63d369d2473f68c85f3` · [route](../notes/2026-12-14-sole-uniform-window-route.md)

## Ordinary results

* **PASS** by an independent reader for
  [symbolic inspection](../notes/2026-12-14-sole-uniform-window.md)
  at SHA-256 `daaa60e6207d08232a60db1d96609645908d757c30e26c66b73a7310da63ca00`
  and [implementation](../experiments/sole_uniform/window.py)
  at `814ff6400e1f479883695b8b6cc732d3f70257943c8f205c9e84351f0beb5e41`.
  The delayed products and the limited
  predecessor lists give the required actual
  terms, including after aligned layers.
  The affine threshold is additional to the
  earlier stage bounds. The permission to
  use higher separation depends on the
  earlier steps. The symbolic test enforces
  this condition. Concrete replay checks
  the observations along specified paths.
  This was a static review.
* **PASS** by a second reader for
  [the depth example](../notes/2026-12-14-sole-uniform-depth.md)
  at `a21aeb89e85c0b5505602bd07a4d720ce1c4e5f0de94fe729b11c7f687f6f763`.
  The four offsets are independent of n and
  the single F mark Y has one possible
  intervention. The paired terms agree on
  shorter paths, including the permitted
  later-tag checks. The prescribed path
  lengths are 2n−3 and 2n−2, including n=5.
  This refutes a bound in terms of the
  offsets and d alone for these observations.

Both readings assume the earlier two-square
products and slot proof. Neither result
settles all positive ties.

## Lean scope

A third reader checked [the standalone argument](../notes/SoleUniformDepth.lean)
at SHA-256 `8d0a2fb9d0816383cf14f558f21443db5cd84d58976afeb99696d47e0ea3ec0c`
against the depth example and the writer's
log. **PASS** for the conditional statement.
Run from the repository root with Lean v4.33.1.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformDepth.lean
```

The first version used a reserved name and
incorrect rewrite patterns. After repair the
arithmetic tactic used propositional
extensionality and quotient soundness.
The final file instead proves the index
relations directly. All six printed axiom
sets were empty. No explicit imports, new
axioms or proof holes.

Use classes of values for V, c=1 on the
ground and c=0 for unary arguments. Take
q=c+2, k=n−1 and l=k−1−q. H is M(F).
The `Inputs` hypotheses specify the
recurrence, the nonrigid seed, subsequent
rigidity and the rigid B products. The
only required projection laws are for
products with rigid operator.

* `beginning` gives `Agree` below n. At
  positive depth this permits equality
  directly, otherwise it requires two
  rigid terms with agreement on both
  children at the preceding depth.
* `split` computes the n right choices,
  and `lastLeft` and `lastRight` give
  the final incompatible rigidity tests.
  `distinguish` combines the bounds on
  one pair and `different` excludes
  equality.
* This source does not encode literal
  later tags, counts or hole stopping.
  The common J spine and S equations
  in the ordinary proof justify the tag
  assertions. The actual positive prefix
  on the separating path is also an
  ordinary calculation.

[Finite checks](../experiments/sole_uniform/README.md#both-children-of-a-possible-switch)
on Python 3.12.4 gave output SHA-256
`c5f4439b2bf72a0b207c7bceb366e6f820890cf71d214b723c59f0147ed8eca0`
and `4826b16fe618db03288407759225db7c27c924836d1384e3a742d2dda72ac441`.
The depth family increases the length of
the letter. Can the full syntax give a
uniform sufficient depth or a different
termination argument?
