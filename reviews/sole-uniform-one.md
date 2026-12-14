# Review of the single nonleaf argument

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [argument](../notes/2026-12-14-sole-uniform-one.md) · base `1dddb73ece0089bbabb2cbe7a5f07152442bfb6a`

Two independent read-only mathematical reviews passed the
sections assigned. Initial source SHA-256
`94910c36c680296dd3fd16cc4d92734fa490732a1dabd7c4d6849ca85c517337`.

* §§1–2. The E_j double prefix and all three products at
  (1,0) satisfy the representative and cancellation tests.
  The same record must be replaced only **after** computing
  and shifting the numerical coordinates. Replacing it at
  the X,Y test would change the asymptotic shifts. The note
  now states the order. A missing D at R>0 forces the chosen
  jump to be the sole record on zeros. The d=1 innermost
  layer is prefixed but k≥1 still leaves a rigid right
  child at a positive Z_k. The 2H and 3H bounds, block
  sizes with zero gap, two-hole prefix allowance and cost
  estimates apply.
* §3. A fresh reader verified the right comb proof including
  u=1, v=0, t=1 and the empty outer list. The mixed recursion
  terminates independently of the stack equations at every
  j, including zero. The four rows give an active pair within
  three transitions. Each opening has one distinct successor
  literal. The representative starts from words at that pair,
  independently of the equation. The y x orbit has finite
  closure, while the x y stops have disjoint subsequent
  trajectories by residues. Unit projection costs suffice
  to justify deletion. The ground closure proof uses the
  exact arity-one instance of C121.

Revised SHA-256
`41dc65217353d213c1dc525c5955d1b09b3936fcec3e01452ef0360a3d30768c`.
[Direct checks](../experiments/sole_uniform/README.md#one-position).
These reviews do not cover the excluded prefix cycles.
