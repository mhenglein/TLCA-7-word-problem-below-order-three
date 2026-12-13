# Reconstructing the two-letter proof

13 December 2026 · [issue 231](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/231) · [A120](../research/approaches/A120.md)

An independent Codex reader started from [TLCA 7](https://tlca.di.unito.it/opltlca/problem7.pdf), [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html) and the proposed paper. The reader had no Lean files or earlier reviews. This record summarizes the reports, including the objections. It is an internal review.

## First reading

Draft SHA-256 `15d12eb7906ef92f83014e7f378973a236228fc2b2a1fc2050fc140a6efa6c37`. **Changes required.** The reader reconstructed the cancellation rules, the seven initial values F(0) through F(6), the induction step, both switch rows and the bound H ≤ 4P−2. The reader also accepted the same-time sufficiency argument. The converse and circuit description were too short.

1. Two singleton state sets containing distinct variables could collapse if the same substitution acted on both sets. The phrase allowing any substitution did not specify what was held fixed.
2. The finite tree M needed a quotient expression, a recursive digit test, the conditional constant, row induction, the 184 offset and enough space for temporary sums.

## Second reading

Draft SHA-256 `17dcf82f8e5be6314113a5349a72c704186d17297bb47a930f3733e8a7d0adf8`. The fixed sets addressed the counterexample. The proof assigns only a new test variable at that step. Live words remain live after a probe. The three splits now treat both marked children and a bare recursive head.

The reader reconstructed the quotient by applying T at height 6m−7 to G at 7m−6, obtaining G at m+2, then decrementing twice. Conjunction retrieves the base-six row. The conditional operation contributes j or zero after the compensating decrement. The true row adds its multiples and units and subtracts its offset. Scaling to 6(f(n)+184) before a final conditional quotient yields f(n)+185 or 1 as required. The positivity and reference bounds checked out.

The reader retained a small dissent. The displayed implication needed the existence of a finite comparison as a premise. The closed-state application needed an explicit sentence. The growth argument could give the short addition bound.

## Final reconstruction

[Revision b5fdc51](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/b5fdc51e817c62d159d81af3d666e88b249dc53d/paper/tlca7.tex), SHA-256 `a5b0e58b3ca81d3f619cb87232b8800eea3fbf8937ffce15580da227213ed162`. **No remaining substantive objection.** The statement now includes the premise, keeps the orbits fixed and specifies the closed inputs. Each growth step adds at least one twelfth of the initial height. The reader accepted both the compiler calculation and the uniform halting map using arbitrary machine configurations. The old obstruction applies even to the new alphabet since T is linear and the multiplicities in X are at least nine and three.

The reader treated the interpreter and Appendix G as cited lemmas. The [formal reader](pair-formal.md) checked these independently. The [last edit](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/935ef78a9bb6822feef09f83589900653fd25f55) only names the varying index and clarifies the length on page 8. The two proofs at issue on pages 2–3 and 6–7 are unchanged. No claim is made about equivalence with arbitrary asynchronous meetings, weak forward reachability or a one-letter alphabet.
