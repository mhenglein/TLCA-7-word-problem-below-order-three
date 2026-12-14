# Review of the second-slot test

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-second-route.md) · base `2b67581a4f2e7ed654d5ff37f09d8d9430f40d73`

[Theorem](../notes/2026-12-14-sole-uniform-second-run.md)
`0a3fad7d6c1e41ad1b39c57516ddac61ad25b3656ef33162f5f6c2f099c480b0`.
An **ordinary proof** using the
previous presentation, last visits,
joint deletion and finite comparison
including [C121](../research/claims/C121.md).
This resolves the last example in the
[sibling review](sole-uniform-sibling.md).

## Independent readings

* [Walk](../notes/2026-12-14-sole-uniform-second-walk.md)
  `6e59588423430b3786e04195ff865987493de99e49b593dbea5dc50ef68f452b`
  **PASS** including low starts,
  freshness and the zero-free interval.
* [Ground](../notes/2026-12-14-sole-uniform-second-ground.md)
  `2128c0bfb2471f0c14f124c80f3a5a48394fff45199ac406d2c6fd3c2e771004`
  **PASS** with stronger bounds
  imported for V₁=y. Made explicit in
  `527b74a072a64286658d6c4c0471e903bac6aea941e2e1030a3ca3df688b90da`.
* [High observation](../notes/2026-12-14-sole-uniform-second-origin.md)
  `4e8bfe4b9368fb05bdc94d7457e3f0192f55ef6e08ac50e1138e9814c4f24991`
  **PASS** including the least
  representative, prefixes, inactive
  names and h+3 bound.
* [Unary](../notes/2026-12-14-sole-uniform-second-unary.md)
  `ce0e203b2024284c92885bde8be93b78591394bf042d6958423e07b858472c11`
  **PASS** including n=0,1,
  the possible free U, the three
  delay comparisons and the exception
  at t=d−1 in the reverse direction.
* The statement and paired-tree
  application received a separate
  **PASS** including the third
  and fourth products and bounds.

## Checked part

[Lean](../notes/SoleUniformOrigin.lean)
`180c8d7a1def45693d9ae3ba578376e03d518d13ddb8ca424093e673dc6dd8c1`.
`lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformOrigin.lean`
**PASS**. Six reports for split,
run, move, small, origin and nonreturn
give no axioms. Initial binder errors
were fixed and the arithmetic was
proved directly. Independent readback
**PASS**. Use 4B for the field B.
Given the one-opening bounds, literal
spines and transport to the minimum
representative, the proof checks that
an arbitrary left run costs one
increment and a high observation with
bounded right count has strictly
smaller argument size. Establishing
these hypotheses on the products,
applying the bound and deciding
conversion are ordinary steps.

## Bounded control

[Commands and limits](../experiments/sole_uniform/README.md#a-second-slot-x).
[Source](../experiments/sole_uniform/second_run.py)
`e7b7439ee53c3fb9a2792accd3f3ece4cff87b7b58938e31dc6262f3acccbd6f`.
[Output](../results/sole-uniform-second-run.json)
`8b8f19d4f507a7e65f338c211471dce6789e3004321929278080eb18ca2fb5b0`.
**PASS** on 981 assignments. Of
118,869 ground positions, 118,817
differed on an observation, 38
stopped on one side and 14 needed
the second branch. The unary check
found 873 large prefixes and 27
free unary names. The remaining
81 first slots have no x. Initially
a short outer prefix at (y y) x
hid a free unary from the detector.
The test now strips a short prefix
before checking the free name and
keeps a high prefix as an observation.

Independent static review **PASS**
on the code, digests and counts.
The control checks sampled ground
positions and unary observations
only. Clean reproduction **NOT RUN**.

The general one-letter question
remains **open**. Can a necessary
match survive inside a slot of the
inner layer?
