# Review of the two finite bounds with a final y

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-spaced-route.md) · base `59d53f17bcf22c323f779de9e092328cdde46ce4`

[Theorem and construction](../notes/2026-12-14-sole-uniform-spaced.md)
`d2fd11876d9c1ab158de9be0ffce1af2eeba12beb84f093476cfb1143566e042`
**PASS**, independent static review
of the ordinary argument. The
finite comparison applies after
the U edit. S is bounded after
that edit. Free names are retained.
The short cases use earlier
decisions. At d=4 rigidity after
the third product suffices.
Separate review of the t>2
extension **PASS**. The last
zero and first positive observation
can be at different offsets.
The second product at a positive
stack remains unchanged.

## Ordinary dependencies

The following are separate
readings with the indicated
sha256 digests, in order of the
parts linked from the theorem.
C121 and the earlier comparison
and product results are imported
at their stated scope.

1. **PASS** on product termination,
   realizations, exposed paths
   and measured upper bounds.
   `24ae6236fa9f671f11c25ee166349bc5bf244ec65736ad9898ffaa03c0fc742b`
2. **PASS** on stack freshness,
   alignment and the intermediate
   range at
   `e4786b0e0a35c2e17bebecc8cbeafdc0276288f5348532ebdf9a84debccac870`.
   Made the active qualification
   explicit at
   `5838af9965605dbf7a794e2731b1893161ae12e89bec067a24e77d17530b6b83`.
3. **PASS** on extended terms,
   both lowering statements and
   the stronger literal J assertion.
   `612fcd9bb9f4329ceb981c6153d9d376c96949170a5e7db99d9a285a0900391b`
4. **PASS** on the rank argument
   including the second F for Q_t.
   `df68a60186c4b5c7b0c7b0282a096dd31e1d53083c48a3b5d8cfb4ac4181ae0d`
5. **PASS** on the special products,
   level costs and both ceilings.
   `e8a134d993d0230d7739f1c1833e7cd10cca63dd340c8a3cfd5ff1667d5b4476`
6. **PASS** on disjointness and
   nonreturn. A guard mentioning
   only S,Z would miss a literal
   J at the first product of U.
   The reviewed guard covers it.
   `f295ad3afbd5c6cade4949ef8ad1bb836d5675a0e27d4ca79cf7d3ce12daf455`
7. **PASS** on the two opposing
   jumps, short contexts and
   intermediate mark exclusions.
   `78728c35e85978aa484f24ab90d865b20971b7ae0c7742914741ba76aa9217ba`
8. **PASS** on actual left
   comparisons and the budget
   for a raw-child step.
   `e4464b81888899f38fd1d0c91162b1f9d8f55902b71b6e0c315377a50b673857`
9. **PASS** on the shifted floor,
   surviving names and literal J
   strengthening at
   `865b5a3dc6f698682be808e13a1f219d38531977d7191f9800dd29546457a365`.
   Corrected “no labels” to
   “no U or Z labels” since S
   can be introduced.
   `264fdd9abb145bc4ea4c8a49c66fa9257238998087e9720db552397de490bdb2`
10. **PASS** on shared contexts
    including an earlier mark.
    The remaining d−1 or fewer
    steps can reach a raw only
    at the endpoint in the W
    body. The rank induction
    works over all extra ceilings.
    `e4037af0f243d2c893c44078f8f3401997fad6c69c06e875e77a0f95d846cc2f`

## Separate checks

[Lean](../notes/SoleUniformSpaced.lean)
`dc8b79a65d543f5e1796e9a62b6770f4de6f04012be5ae3c7a99f16822311e23`.
An initial elaboration error at
drop required specifying the left
relation. Final
`lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformSpaced.lean`
**PASS**. Empty axiom reports on
append, drop, after, opposing and
exclude. Independent readback
**PASS**. Take X to be the rigid
classes, left the partial deterministic
left step and high the observation
after stripping. The size bound is
part 6 on a minimum representative.
The alternatives in readTest come
from part 7 §1. These hypotheses
and the rest of the theorem are
ordinary proofs.

[Protocol](../experiments/sole_uniform/README.md#an-earlier-x-with-final-y)
· [source](../experiments/sole_uniform/spaced.py)
`a20807ba40269a27a2e875f82501556e18d770a93f6b50f4e1b59fc7bf7de70f`
· [output](../results/sole-uniform-spaced.json)
`77cd4f8c8fd2a98c9375f2ff03bd3aab72a8500f7081082299f26a9baad34e1e`.
**PASS** on 520 letters, 490 tied
in both tables. Across both
presentations there are 159,820
complete blocks and as many
unary tests, 5,200 checks of
each end and 1,040 first products.
Independent static readback **PASS**.
This is bounded evidence. No
implementation of the new decision
bounds. Clean reproduction **NOT RUN**.

The unrestricted problem remains
**open**. Can an observation
inside a composite slot suffice?
