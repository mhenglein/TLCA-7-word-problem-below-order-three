# Transfer from the opposite row with a prescribed suffix

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `f99196f7562574a46655d34645e7f76b69df06b4` · [route](../notes/2026-12-14-sole-uniform-slot-route.md)

Two independent reviews of the
[ordinary argument](../notes/2026-12-14-sole-uniform-slot.md)
at SHA-256 `aad0e97e55a0bc3f9c5465ecb45fea74b81fb259f98f0289c2d6f875bf5f1f83`.

* **PASS** for the ground application. The
  last visit retains the exact suffix. The
  record of Y and all subsequent positions
  belong to D_X, including at t=1. The
  required E slot is g+2. The last step
  of the H_N run excludes a prefixed
  operand. The extra product in slot three
  is accounted for. Both examples pass.
* **PASS** for the unary application.
  The resets recover the original parameter
  even at matches in W. Both Y continuations
  work on that parameter. The early slots
  and the observation at the last first
  product of H have the needed exclusions.
  The two examples also check out here.

These readings assume the previous two-square
products, positive cut, two intermediate sets,
turn observations, parameter recovery and
the finite comparison after both restrictions.

## Lean scope

A third reader checked [the transport proof](../notes/SoleUniformSlot.lean)
at SHA-256 `4f7b6cabea1997877c96dc1f854365d21c33138ab190fc0f2c4d1a30d41e5d5d`
and the writer's log. **PASS** for the conditional
implication. Run from the root with Lean v4.33.1.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformSlot.lean
```

The first compile required explicit binder
types on the inductive constructors. All
three printed axiom sets in the repaired
version were empty. No explicit imports,
new axioms or proof holes.

* `outside` uses persistence of the side set
  at low steps and absence of the target.
  `transport` returns an intervention or
  the full suffix through low roots.
  `switch` rules out the latter alternative
  for a starting match in the side set.
* Both resets are hypotheses at all wide
  matches. The two representatives alone
  would not give this property. The theorem
  assumes transfer of the **same direction**.
  The prefix before the intervention uses
  the given Route. The chosen intervention
  need not be first on an unmodified track.
  The initial step from a low representative,
  the concrete guards, the exclusions of the
  possible interventions and descent across
  ceilings are ordinary arguments.

[Finite checks](../experiments/sole_uniform/README.md#the-required-slot)
on Python 3.12.4 gave output SHA-256
`d471b47fbe70a27301f1dffb5684cb2321383414ecfa80e914f5aff479f338b3`.
A candidate can survive all observed right
counts on the selected suffix. Can a bounded
inspection of the unselected siblings exclude
the surviving alignments?
