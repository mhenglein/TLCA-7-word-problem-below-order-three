# Review of the third application

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-third-route.md) · base `a9f1df3fab4f54a174c495b22d19e8582773cc19`

[Theorem](../notes/2026-12-14-sole-uniform-third.md)
`5b5f051831d5fc5199c6bbf8990810ef9161d376be5e8124c5557ad64f659ba7`.
Independent end-to-end static
review **PASS**. The earlier
first-return decision supplies
the needed slot occurrence
in the remaining ties. The
floor and level increases are
effective. The claim covers
finite closed words on P.
The full decision is ordinary.

## Dependencies

* [Products](../notes/2026-12-14-sole-uniform-third-products.md)
  `665dc46bc84153e594f6ab9e2bb7fe6d8b0ddb1bfd27ebad4f3e718f1dc0cadc`
  **PASS** on the exception,
  the symbolic systems and the
  bounds through arbitrary right
  walks. A direct last right
  observation fails on zero.
  Iterating f in a Q₀ orbit
  preserves the maximum of the
  initial and template bounds.
* [Separation](../notes/2026-12-14-sole-uniform-third-zero.md)
  `8872b3841d08dcda78b1291820ca0e11b89ba97f6fb7d283090ebd6db1ec36cf`
  **PASS** including the s=0
  square, an x-terminal comb
  and the special-value check
  before collapse.
* [Retention](../notes/2026-12-14-sole-uniform-third-retention.md)
  `d8d21749484d8f690c37c4304f8457be2a493d12e8e42f6602a2536216d61ab9`
  **PASS**. The suggested edit
  to expose a possible Q₀ at
  K(1,0) restores the literal
  J requirement of [the original
  proof](sole-uniform-spaced.md).
  Positive stack ends retain
  their original projections.
  At the last common layer
  two zero ends require no
  proper subreduct of their
  own. This preserves both
  rank bounds of [the hidden-slot
  decision](sole-uniform-final-y.md).

## Checked implication

[Lean](../notes/SoleUniformThird.lean)
`b1d25788ef32d4f4d03694e322b9281b556a68ad7d76ae01ad8d134ba98448b2`
with
`lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformThird.lean`
**PASS**. An initial rewrite
in orbit was replaced by
application of congruence.
Empty axiom reports for orbit,
forced, embedded, shorter,
noPeriod and separate.
Independent readback **PASS**.
Use u=U, v=b, w=B, a=s+1 in
forced, with Q left and right
as in part 1. Seen counts
exactly the left choices in
an observation of the high
stack or prefix. Its first
rule uses the right orbit,
its pull rule uses part 2 §3
at one iteration of f. The
proof there works separately
at each iteration and at all
smaller left budgets. These
hypotheses and all remaining
steps are ordinary proofs.

## Bounded checks

[Protocol](../experiments/sole_uniform/README.md#zero-in-a-third-application)
· [source](../experiments/sole_uniform/third.py)
`bddeda37886377c103d5d04964335b2b3127c39c73ab98d4ff6a458473604ec7`
· [output](../results/sole-uniform-third.json)
`8f404c84589590fcf743a50c8401c5b20d09ea114b5bc84e86414292b6600a8b`.
**PASS** with independent static
readback. 156 letters including
124 double ties. Across the
two calculations, 768 direct
returns, 240 with one extra
step and 864 cases of the
iterated form, checked for
10,368 orbit steps. All 552
whole-product candidates gave
literal mismatches through
depth seven. This bounded
computation does not prove
infinite behavior. Clean
reproduction **NOT RUN**.

The unrestricted problem
remains **open**. Can an
infinite right orbit still
identify a positive terminal
stack in the two-slot case?
