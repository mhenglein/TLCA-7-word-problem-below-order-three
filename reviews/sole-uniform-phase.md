# Checking the phase calculation

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [source](../notes/SoleUniformPhase.lean) · [§§6 and 8 of the ordinary proof](../notes/2026-12-14-sole-uniform-hidden.md#8-identifying-the-start-of-a-group)

**PASS.** A separate read-only mathematical reader checked the
source against both updates. The reader flagged a narrower
description of the gaps in the header. The proof admits arbitrary
integer gaps. Reviewed SHA-256 before the header clarification
`9cd2101f333aa214788ec3d57399a18a009c808711ced332c01fed252685aadf`,
after it `88cdd7c6bd66a61da4bd9389383d1d8eedf3e76b815af590c910b56110977641`.
The writer ran Lean 4.33.1 on both. From the repository root use

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformPhase.lean
```

All seven printed axiom sets contain exactly propext,
Classical.choice and Quot.sound. The standalone file uses
Lean's standard environment and adds no axiom. It is outside
the shared audit and replay inventory.

## What is supplied

A pattern has n≥2 slots with X at zero and Y at one. The common
coefficient d is a positive integer. The two comparisons use
the same slots, gaps and update, either (a−1,b) or (b−1,a).
The hypothesis `agree` with r<n compares 2n consecutive
distances between run starts from slot zero against a sequence
starting at slot r. Its wrapped positions reach the third
group. Agreement of the labels at corresponding positions
is not a hypothesis.

## What is proved

`recover` gives r=0 and equality of both assignment coordinates.
In the fixed case the X slots are preserved since exactly
these distances decrease. In the swapping case add successive
groups at each slot, using twice the gap minus d on X
and twice the gap on Y. Each resulting distance drops by d
at each update. In either case the potential n g(k)+d k has
constant difference along the relevant rotation. Its maximum
and minimum on the invariant finite set force zero difference.
Integrality then forces zero rotation. The first two distances
recover the assignments.

The construction and alignment of actual runs, the early
literal, the deletion argument and the decision procedure
are ordinary mathematics. This theorem checks one implication
inside the proof.
