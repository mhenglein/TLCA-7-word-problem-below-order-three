# What the standalone Lean argument proves

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [source](../notes/SoleUniform.lean) · [ordinary argument](../notes/2026-12-14-sole-uniform.md) §§2–4

A read-only Codex reader checked the mathematical interpretation
and the elaborator log separately from the writer. **PASS** at
SHA-256 `c58e4fadd5fe8471b9901a166a786d3348350159d6afb726beaa2cc2c1dff269`.
The reader also confirmed the revised table construction in
[the finite note](../notes/2026-12-14-sole-uniform-finite.md)
at `44624da1b21de49b59fad06460695e0d3d8d9e49a4c3ee4d3c07e5f9c9200f5c`.

Run from the root with the toolchain in `formal/lean-toolchain`.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniform.lean
```

Lean 4.33.1 compiled the file. The eleven printed axiom sets were

| Results | Dependencies |
|---|---|
| firstEq, carry | none |
| atSuffix | propext |
| noRise, observed | propext, Quot.sound |
| high, readPair, largeFirst, extract, locate, separate | propext, Classical.choice, Quot.sound |

No new axiom, admission or external library is used. This is a
standalone elaboration and kernel check. The file is outside the
shared audit and replay inventory.

## Interpretation

* At follows the two next-constant rules at their exact offsets.
  Trace takes the base paper's alignment, two entries in a group,
  and transition observations as hypotheses. Take t=h+8.
  The index d·p−2 is zero-based. It is the last star for
  a positive group of first index p and the penultimate entry of
  block W_{p−1} for a longer group.
* A Match records the first literal and how far away it is.
  Supply its observation agreement by projection, the numerical
  bound before reaching that literal, its coordinate bound, the
  last-opening estimate and the two-element support condition.
  The dichotomy for origin allows b≤m even after a K opens.
  The support condition is needed only if b>m.
* observed derives H≤b+2 using the H−1 run at the third
  transition. For an even later literal it reads the penultimate
  H−2 in W_{H−2}, equal to the last entry used on paper. The
  high-position calculation, the F exception, the exact second
  coordinate test and the offset-zero conclusion are internal.
* Walk tracks the opposing supports. If every current literal has
  size <H, an H run on the selected path precludes a K opening,
  so the next support is a subset. Project the path in the **full**
  system, even if comparing the stop with itself. The terminal
  Match needs no allowed-region condition. The initial Match
  does. The source lemma only asks about maximum at least H,
  implied by the paper's condition at s≤H.
* separate proves offset zero and coordinates a,H. For a rigid
  term offset zero means that its first literal is the root.
  Set L=h+5 and use the displayed margins of §3.

The projection and trace construction, no-x-y alternative, rule
deletions, remaining cutoffs, automaton comparison and link to βη
are ordinary arguments here. The separate [C121](../research/claims/C121.md)
covers the transfer to weak joinability. This file does not check
the whole procedure in Lean.
