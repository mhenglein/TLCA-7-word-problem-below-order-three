# Are all lists of leaves decidable?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `21b6994f3605ed95767a1974b4c7993c79f4f867` · route before proof

Take P x y=x (y V₁ … V_d) where
each V is just x or y. Check which
lengths still lack a direct decision.
An extension of the last two slots to
repetitions would leave several short
spines, so try a separate argument at
this granularity.

* For V₁=x use the [previous decision](2026-12-14-sole-uniform-two.md).
  If V₁=y and d≥3 use the uncut layer
  product of [part 1](2026-12-14-sole-uniform-layer-values.md).
  Each actual growth of a level above
  one requires a zero operator. Test
  the condition that no syntactic
  bottom is mixed. Extend to any
  decidable local test supporting
  direct closure. Verify the finite
  translation still applies when
  the opening root is a name.
* At d=1 use the known Lark result.
  At d=2,y y y and y y x have the
  same periodicity at (P P) P. In
  the first case the new argument
  depends only on y. In the second
  case the product of the periodic
  value with a rigid argument must
  absorb a growing context. Try a
  one-phase version of [trimming](2026-12-14-sole-uniform-periodic.md).
* Distinguish the candidate counts
  by actual projections. A periodic
  unmarked left path may continue
  indefinitely, so include the
  positive-stack cycles, especially
  the loop of length one. For each
  stream product check the word
  representative and the contraction
  law separately. Verify a finite
  comparison for every auxiliary
  call. Use the two signs of the
  [weak criterion](../research/claims/C121.md).
* Test ground openings, the exceptional
  cases on the periodic value and any
  short counterexamples. Record the
  limits and get independent readings
  of the changed arguments. The next
  target afterwards is arbitrary
  earlier slots with repeated final
  arguments.
