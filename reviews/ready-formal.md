# Formal audit of the one-variable theorem

13 December 2026 · [issue 85](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/85) · [reviewed tree](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/9fe6b73d61afedaa14b2a2b6aaf59bf80325620c/formal)

An independent read-only reviewer inspected the two Lean modules against the target and the [ordinary draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/0b21974f61549ae9584a0f7c6418d5ae001e9bfc/notes/2026-12-13-ready.md). This is the integrator's summary. The reviewer found no critical proof or scope error. The ordinary reader's two wording corrections do not change the theorem.

- `WeakOpen.confluence` joins arbitrary finite open paths. It covers both application contexts and contractions of saturated unary and binary heads. It does not infer weak equality from conversion.
- `Small.after` joins an existing witness with a competing step. The partial binary inversion in `partial_path` and `Small.pop` cannot discard its argument. A stack is nonempty, right-associated and entirely binary.
- `Good.step` handles both kinds of copying and erasure by constructing a family in which every new application satisfies the required implication. `reflect_terminal` lifts a step at its original position. Thus renaming needs no injectivity condition.
- `Reach.good` includes the two child selections and arbitrary variable append, even on the side not ready for the guarded rule. The set may be larger than the actual comparison branches. That direction suffices. `ready_small` handles all three ready forms.
- `keeps_one`, `two_names` and `impossible_partial` distinguish the partial projection, the two-variable application and the excluded combination. `Uses` treats atoms as closed, counting only names at variable leaves.

The reviewer emphasized that existence supplies no effective way to choose the reduct or decide the unrestricted problem. There is no outstanding dissent on the stated theorem. The integrator read back the declarations, checked the exact axiom reports and kept the formalization separate from the ordinary sharpening in Section 3.
