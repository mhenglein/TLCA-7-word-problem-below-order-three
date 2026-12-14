# A restriction on ground rules with longer unary spines

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `6238c821f4b658b29f5723ca8d8c5390a2e99a9e` · [route](../notes/2026-12-14-sole-uniform-retain-route.md)

An independent reader checked the
[ordinary reduction](../notes/2026-12-14-sole-uniform-retain.md)
at SHA-256 `0e4306bca4dcb548b09d4f5428b74f67c67574fbc64ba0b206ead9161d7dd55c`
and the [Lean argument](../notes/SoleUniformRetain.lean)
at `769f032af3f50c771967dc2bc96ab98cace2708342e0303af0c4e1236239b67e`.

**PASS** conditional on the two-square products,
the common-reduct argument and weak transfer.
The Q bound is needed. The stack symbols in
a parameter are only copied. Two intervals
of length h+2 cover the ground exits even
without a positive restriction. At d≥3 the
all-leaf case is consistent with the products,
including the first three steps at K(1,0).
At d=2 with a single leaf after the first x
use the cited uniform decisions separately.

The new step for a retained U is to propagate
both representatives along the prescribed
left choices. If a pair is already equivalent
in the restricted congruence, all remaining
steps preserve that equivalence. Otherwise
both representatives are available at the
end. Induction uses the parameter reduct,
with no size assumption at intermediate steps.

Run from the repository root with Lean v4.33.1.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformRetain.lean
```

The independent reader inspected the writer's
log. All three printed axiom sets are empty.
No explicit imports, new axioms or proof holes.
The source checks only the extra iteration and
fold back to the original pair. It assumes the
one-step alternative, the two projection laws,
the simultaneous spine and the endpoint induction
hypothesis. The original one-step argument is
also available abstractly in [C145](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5d1998d83a21c3ca8eff4bd714b25e87add670a6/research/claims/C145.md).
Neither standalone lemma checks the concrete
product bounds or supplies the full retention
proof.

The two integers in the search are fixed per
letter. The number of retained ground equations
can vary with the inputs. The main outstanding
question is whether infinitely many unary
parameters can be handled with a fixed number
of questions independent of that ground bound.
