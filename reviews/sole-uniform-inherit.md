# Review of the right-turn argument

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](../notes/2026-12-14-sole-uniform-inherit-route.md) · base `3c3e82131b4f57495640087438850de3ad49e43d`

**PASS with a clarification** by an independent reader of
[the ordinary proof](../notes/2026-12-14-sole-uniform-inherit.md)
at `ca1638b05a4bd7d7974ebdacf5a71f74d3f543f073d63f6e7efbc696ea86ec03`.
The segment proofs preserve the literal parameter.
A right turn from a left residual needs at most one
increase. The extra increase for support at the end
of an arbitrary left walk is separate. The selected
paths include the second-slot formulas, mixed orders
and both orientations of a nested argument.

The template conclusion is for **rigid** intermediate
positions. In the four-unit example replacing (x y) x
by x ((x y) x) gives a prefixed position on the path.
Prefix stripping still works. Such a position cannot
match either assigned root. The text now says this
explicitly.

**Kernel check.** The writer ran

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformInherit.lean
```

The [standalone source](../notes/SoleUniformInherit.lean)
at `460592e0aa554d44965c6c823ad1361f46a6c2d0e450182e0f5ed8c563f2f226`
has no explicit imports. An initial binder error was
corrected. The first working proof chose smallest
representatives by classical logic. The current proof
descends by the **sum** of two sizes. Its four printed
declarations have no axiom dependencies. A separate
reader checked the source and log against §§1–2.
**PASS** for the abstract implications.

* Path consists of one-turn segments with a final
  zero-cost suffix. Given the two segment bounds,
  origin recovers an initial literal on the same
  parameter with index still above the baseline.
* Template assumes closure, congruence, the location
  of high labels and a transport hypothesis. In
  particular transfer already supplies a matched path
  and agreement at its endpoint parameter. Given that
  hypothesis, eitherSmaller and identify force equal
  parameters in any template comparison. NoReturn
  (`noReturn`) also assumes a proper-subterm bound
  for a high label on an arbitrary allowed term.

The concrete hypotheses, especially transport by
higher separation, the existence of the paths and
their bounds, remain ordinary proofs. No general
root separation follows from equality of parameters.
The next test is a simultaneous cut with a nested
selected record.
