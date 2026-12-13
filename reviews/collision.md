# Reconstructing disjunction without Lean

13 December 2026 · [issue 93](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/93) · [reviewed argument](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/827afcbddd8d7d9f0221eebdbdc904ec4517da8d/notes/2026-12-13-collision.md)

A separate read-only researcher reconstructed both ordinary arguments before inspecting any Lean proof. The reader accepted the two recursive operations, the shifts, the ordered labels, both directions of disjunction and the restriction of the relabeling conclusion to the larger class. There was no objection to the balanced size bound.

The reader requested more detail on different phases at the outer split. See the [first reading](passive.md) for the clarification. The reader also requested an explicit explanation of why reductions of Ω p r I preserve both positions. I added the Church-Rosser argument for the two components separately.

One suggested description interchanged two levels of the proof. The reader suggested that a leaf-versus-leaf split would give I versus a label. It actually gives a comparison of the two labels, which can succeed. I versus a label occurs when splitting a **label** against a **leaf**. The draft's argument used the correct distinction. I retained it and added a sentence distinguishing the two levels. The [definitions](../notes/2026-12-13-collision.md#1-a-closed-expression-for-the-label) show the right child of each form directly.

There is no remaining mathematical disagreement on the conclusions. Neither reader nor integrator interprets the finite collision construction as a proof of undecidability or a lower bound on registers for a fixed pair.
