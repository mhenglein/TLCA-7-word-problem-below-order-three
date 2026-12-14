# A review of the two direct jumps

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](../notes/2026-12-14-sole-uniform-direct-route.md) · base `54254c0e75f8067d97ede149f33d46b45d954bde`

At the base commit, all twelve prior control outputs
matched byte for byte on Python 3.12.4. All four
standalone Lean checks through SoleUniformShortest
passed on 4.33.1, one thread. The command
`python3 scripts/check.py --experiments` passed
36 infrastructure tests and 11 scheduled manifest
experiments. Shared formal build **NOT RUN**.
Fresh-checkout replay **NOT RUN**.

Two independent mathematical readers reviewed the
[direct proof](../notes/2026-12-14-sole-uniform-direct.md)
at SHA-256 `6e81c7e8d45d3e3067f65ecc9a790e746c87fe37d728f33669c83d0937ee450b`.

* **PASS** on §§1–2. The two openings fit the next
  stage. The slot thresholds give right arguments
  attached to rigid operators. Offsets at the
  second run use the observation immediately before
  the short part. The first reader independently
  identified the later zero and right-return tests
  of the next extension.
* **PASS** on §§3–4 and the descent interface.
  The high observation is d steps from the parameter.
  In the short case later separation is used at
  the endpoint during the ceiling induction. A
  matching parameter in the current set cannot
  itself be the absent later root. Equality at the
  later root identifies the parameters. A periodic
  trajectory in the ceiling congruence would yield
  one in the full unary congruence after the ground
  cut. This is where the ground cut is needed.

The second reader separately gave **PASS** on the
[extension](../notes/2026-12-14-sole-uniform-direct-last.md)
at `92ed85e059b5c27885978f466eaba84968a6337d47c24bb98b38c72cca2f09a4`.
The former last-argument condition was used only
twice. When the last argument is x^u y its count
can agree at one position. In the unary case the
proposed match forces a positive right return of
count above P. Only two possible root shapes remain,
both giving a proper subterm in the same class.

The [control runs](../experiments/sole_uniform/README.md#simultaneous-direct-jumps)
include shifts in both directions, the case C=0
and actual collisions of the last count. They are
bounded. These new simultaneous arguments have
ordinary proofs. The abstract Lean result about a
single assigned symbol does not prove this step.
Does the decision extend to maximal records occurring
only inside larger arguments?
