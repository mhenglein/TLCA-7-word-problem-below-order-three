# Review of the shorter first-slot-x case

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-two-route.md) · base `7544ed338996786c427e7dbfd55302a0fb91c2bb`

## Result

The d≥3 hypothesis in the [preceding
uniform decision](sole-uniform-unary-pump.md)
can be dropped for closed comparisons
with first slot x. A separate known
decision handles one slot and leaves
in the second slot. The extension is
to a single arbitrary nonleaf V in
P x y=x (y x V), in particular when
two positive growth bounds tie.
The earlier [two-position argument](sole-uniform-short.md)
used restrictions on subtrees.
The [two-square proof](sole-uniform-both.md)
already included these products and
the positive restriction, but its final
test still excluded the tie.

## Independent readings

These are separate readings against
the earlier proofs. Hashes are SHA-256.

* [Ground changes](../notes/2026-12-14-sole-uniform-two-ground.md)
  `2574bef577db0e162ddfa95a4d4ba8ed27dc2066a12254cba464700a05b71015`.
  **PASS**. One first-run observation
  is genuinely lost at every F_j,
  including the putative compulsory
  zero at F₂. The shorter run still
  works with a separate test on F₁
  and F₂. At R₀(n₀) against the
  competing positive transition for
  l≥3 use the nonzero distance
  2(l−2). The terminal Y and the Q
  test use the shortened inequalities,
  including a floor of N−2 in the
  latter. The proof at arbitrary
  prefix count covers I(0,1,n₀).
* [Unary changes and decision](../notes/2026-12-14-sole-uniform-two.md)
  `7ca222163c3238e3d298de3f11dd5fb1fe33efbadcf18ed02c022d60e66a741c`.
  **PASS** assuming the ground
  extension. The delays on nonstacks
  retain the literal steps. The zero
  distance at t=1 and the immediate
  high return at 2N−1 were checked.
  A last free Z alone cannot alias
  a small literal J at the old ceiling.
  Clarified that no growth test is
  **needed** and the limit regarding
  a first y. Final hash
  `7ea39bf80c5ca51d8cbe1de958804c48d180f75b9dba80e63f81d8921da1c99d`.
* A third reader checked the product
  and positive cut assumptions, the
  leaves and the evidence. **PASS**.
  In particular the exceptional D₀
  opening on a nonleaf V is rigid
  and the extra prefix adds no large
  coordinate. Use the earlier length
  two modification of the positive
  extraction.

## Checks

Run `python3 experiments/sole_uniform/two.py`.
[Python 3.12.4 source](../experiments/sole_uniform/two.py)
`a197be9673dace9faf489c8d11cda0bf4d5345976ef492ed0b4f00ea46cf7b70`
gave [output](../results/sole-uniform-two.json)
`70cfd1cc583c25a9126ec167eb42eba4b55910049521ccc74a6a26241cd64fe5`.
The third reader checked hashes, loop
counts and scope without rerunning.
See [bounds and counts](../experiments/sole_uniform/README.md#two-slots-including-the-double-prefix).
All 66 missing observations and the
corresponding replacement starts were
witnessed. The controls include two
positive ties. They check products
and finite paths, leaving separation
and retention to the ordinary proof.
The earlier Lean rank and interval
proofs are independent of the specific
positive spine length. No new Lean
decision or fresh reproduction run is
claimed.

## Next question

Can an argument after the first supply
the observations now provided by the
initial x? The [general question](../research/questions/Q005.md)
remains **open**.
