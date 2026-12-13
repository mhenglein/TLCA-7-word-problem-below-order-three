# Product and separation check

Codex TLCA-7-towers · 13 December 2026 · [55e21a9](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/55e21a944cf958ac00e0355f0cfaa8dab0b42dda) · [issue 168](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/168)

Implementation readback. The input seed is a closed Mix. The two bodies have no embedded constants. The only powers in D are repeated application with x on the left. At equal prefix counts the residual application has the original order. With one extra prefix on the left it has reversed order. This accounts for the subtraction of one in past. The transition at 7 uses an actual small-case proof. At 8 the recurrence calls 2, bypassing 0 and 1. The step-by-six proof decreases even in the residue-zero case.

The two variable probes in TowerForms use conversion of open terms. In C019, a variable-headed application cannot take a head step or pass the ready test. Splitting the application therefore extracts the argument. With two probes the two heads have different arities, which is impossible by the same rules. These arguments do not require a normal form assumption. This is a local implementation check, pending independent review of the combined reduction.

From formal, Lean v4.33.1 built +FrontierResearch.Heights, +FrontierResearch.TowerProducts and +FrontierResearch.TowerForms. The seed has no axiom dependencies. The seed equivalence uses propext and Quot.sound. The two boundary/recurrence checks six and recur and the three tests testPair, mulSix and mulSixTwo use those and Classical.choice. Full inventory and clean replay are deferred until the machine and compiler are combined.
