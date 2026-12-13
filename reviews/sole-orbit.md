# Independent reading of the asynchronous comparison proof

13 December 2026 · [issue 240](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/240) · internal mathematical review by a separate Codex reader, recorded by the integrator.

The reader started from [ef6e596](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/ef6e596688262436c29f45a297f4ff7003a55679/notes/2026-12-13-sole-orbit.md) without the new Lean code. The rank, restoration of steps on the operator and diagonal cancellation support the proposed comparison. An unmatched step must respect both rank and the distinction between partial and saturated words. The extra last x of the older tagged family cannot be assumed here.

Two scope objections mattered. A saturated word of rank two need not be a call on an open term. P z z with z free is a counterexample. Also D(a) A(b) can have unrelated seeds. Such an intermediate reduct has no reason to be a chain of unary substitutions on a single input subtree. The finite graph must contain only the closed requests *after* splitting this term, never all the reducts.

The reader accepted those two corrections in [4eb6dc9](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/4eb6dc9) and requested an explicit uniform bound. [155deee](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/155deee) gives L+2+N factors even before the finitely branching preparation. The integrator checked that the shorter clock adds at most two factors and that the resulting rank bounds the other clock. A factor left on one side does not imply that its opposite side is still saturated. The stopping condition is that at least one chain is exhausted.

Verdict for the [revised argument](../notes/2026-12-13-sole-orbit.md) is positive for a single fixed unary update. The reader did not check a Lean proof or decide other binary updates. The extra statement about weak convertibility only concerns a non-leaf update and uses the ordinary cancellation proof.
