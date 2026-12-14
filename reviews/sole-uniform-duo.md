# Review of the two-slot final y proof

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-duo-route.md) · base `9ee35178aba0cc4f60a23e4adcb611a526c437e0`

[Theorem](../notes/2026-12-14-sole-uniform-duo.md)
`0dd4ff6a0951f10b812f117e76044244220474a09f2213ad45966af800c8247d`.
The decision combines the
[leaf](../notes/2026-12-14-sole-uniform-leaves.md),
[three-slot](sole-uniform-third.md)
and [longer](sole-uniform-final-y.md)
decisions with a new two-slot
argument. This is an ordinary
theorem on finite closed words
on P. There is no normalization
or effective advice hypothesis.

## Independent static checks

* [Products](../notes/2026-12-14-sole-uniform-duo-products.md)
  `e1dc8570e777eb2c6b046476f6825476cbb151e29da261c15262eaedf9efb31c`.
  Two corrections. The whole
  spine cannot be (y^j x) y
  because x y would be absent.
  At a bare special second input
  only one L is available before
  specialization. Rechecked
  `5975ef76aaf0053a93108f746d06d8956776d5ff46af89a0d4d7ea056f0360a9`
  **PASS**.
* [Orbit](../notes/2026-12-14-sole-uniform-duo-orbit.md)
  `8ccfa29a252a78e6d525ba2963f7ccbd43c4a5a97f516f152939e58fd22599b3`
  **PASS** on near-top pairs,
  the 2h+3 segments and loss
  of access to an opaque tail.
* [Cost](../notes/2026-12-14-sole-uniform-duo-cost.md)
  `5530859a5e94073e64da257f6b1ea18865a936125ba586c864fb44bf661392bf`.
  Specify the selected readout.
  An arbitrary parameter can
  offer a cheaper observation.
  Repeat the condition on j
  in the prefixed-operator clause.
  Rechecked all four claims at
  `5a88d7b1e6506a93b1e5b24a701a8e57a1902036bccf05c84a7932f60f099dce`
  **PASS**.
* [Alignment](../notes/2026-12-14-sole-uniform-duo-alignment.md)
  `0b5367e3f3fa6e248fc4a4340c76e55b80f152497ec1893d6f002580ccddd352`
  **PASS** including E at the
  last position and the shift
  of one forced by a final y
  inside V.
* [Ends](../notes/2026-12-14-sole-uniform-duo-ends.md)
  `1ed256e8670f101513bbfac12f74973a3ef970923ef957acb651bed173b05afc`
  **PASS** on first x against
  a repeating path and on b₀.
  Clarified the count bound
  applies only to F choices
  taken and separated right
  walks across stripping at
  `1b5f2e30e5f62cb22b7da828cf45569b6f3a4a73250c93293bada0a0b0d6b922`.
* [Retention](../notes/2026-12-14-sole-uniform-duo-retention.md)
  `480300c6d8895561ecc42958fead082b92b7ae6ec8fff6381ade29f95d5255cf`
  **PASS** on the uses of
  direct stack observations,
  the two scales and the
  [two-bound dependencies](sole-uniform-spaced.md).

## Numerical implication

[Lean](../notes/SoleUniformDuo.lean)
`08283de30ee91743cc277e3828f2f1e19dfb27d5af625eb9d074bf5cd078fe81`.
`lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformDuo.lean`
**PASS** after making the nil
label explicit and splitting
the guard disjunction directly.
Axiom reports on seed, next,
bound, count, orbitBound and
separate use only propext and
Quot.sound at most.

Independent readback **PASS**.
For the competing orbit of
index i take H=h+1, r=2h+4,
J=max(i,J₀+1), using i=0
in the zero case. Then
rH+r+2=2(h+2)²+2≤J<j
and m≤h+1 gives 2m+1<r.
Use ordered K coordinates or
a diagonal for a single index.
One may carry a dummy (0,0)
for empty stages. Read assumes
the trajectory of the observed
label through these segments.
The generation alternatives,
opacity and implication from
equality to Read remain ordinary.

## Bounded evidence

[Protocol](../experiments/sole_uniform/README.md#two-slots-and-positive-orbits)
· [source](../experiments/sole_uniform/duo.py)
`b400ec6f709391d43726dae94e4ef7f89e2167ba24c3d6b9ecbd561c0f67c3e6`
· [output](../results/sole-uniform-duo.json)
`631bd9768e0e9fbb10674f297695766f1c92bf3bf2aa1b81358043c9817d84fc`.
All 96 letters tied twice.
264 hidden and 288 visible x
readouts, 528 y readouts and
4,224 positive orbit checks
**PASS** across two presentations.
A stronger assertion excluding
all low indices **FAILED**.
In 84,048 positions we found
504 occurrences of n₁ from
the zero layer, 288 in the
layer test and 216 in the slot
test. We retained those counts.
All 156 other hits gave the
target at the predicted cost.

The initial search gave 11,928
mismatches to depth 79 and
168 **UNKNOWN**. A trial with
orbit probes and a longer left
walk still left 120 **UNKNOWN**.
Adding the first x probes gave
[the final search](../experiments/sole_uniform/duo_paths.py)
`168e9755d1525045d87d358a9f43811e5eebb395963984d1bdb47ea4da198fdb`
and [output](../results/sole-uniform-duo-paths.json)
`df548d3ab64254b6fd4259fef22949f4416e193d4dcb7354a78143745f1f95bc`.
10,692 orbit probes and 1,404
first x probes gave mismatches.
All 12,096 replayed at the
same address in whole products,
maximum depth 186. No fallback
was needed. Independent static
review of both scripts and
results **PASS**. These tests
do not prove the eventual bounds.
Clean reproduction **NOT RUN**.

The unrestricted problem
remains **open**. Can the
argument handle an application
as the last slot?

Independent end-to-end static
review **PASS** on the six
revised parts together at the
hashes above. The first-return
dispatch supplies the remaining
shape assumptions. The two
ceilings are computable in
order. No circular dependency
or missing stack projection
was found. The local repository
gate passed 36 infrastructure
tests with Python 3.12.4.
