# Review of the two first-return tables

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-exits-route.md) · base `de13b083262b578376c81472d023b44464adf1fb`

[The theorem](../notes/2026-12-14-sole-uniform-exits.md)
gives a sufficient uniform decision,
including the case of two divergent
inputs. The new proof here is ordinary.
It depends on C121 for the weak
comparison, the earlier count and
product proof, the projection argument
for one private symbol, and the
finite lemma with longer left paths.

## Independent proof reading

The reader checked the following
revisions, listed by SHA-256.

* [System](../notes/2026-12-14-sole-uniform-exits-system.md)
  `1afe32d1af5613c2fe6457a4e72ffaa9afa5679cdcad87c6d00b56bb03f9b28b`
  and [ground table](../notes/2026-12-14-sole-uniform-exits-ground.md)
  `ae8cf9c9d2b5644025ae25ea88357fefe7b80df5b74c5c505ea441f98818101a`
  **PASS** on counts, names and
  scores including absent orientations.
  The swap alone keeps the difference
  weight. With XY present, C may lose
  an index and the positive count at
  U can matter.
* [Unary table](../notes/2026-12-14-sole-uniform-exits-unary.md)
  `97c71a8d29f4120c25e5c3163a20c240e338d6527c6055766da6c4a2dc994be6`
  and [cut](../notes/2026-12-14-sole-uniform-exits-cut.md)
  `82c2c7d4f5dd240de4ca432b14ca66ea8eb21b588d75a7b3b4200e01021bbc81`
  **PASS on the cut with two
  corrections**. At one slot the
  square n₁ n₁ can have two prefixes.
  Also a projected path to a nested
  name can use the parameter of a
  low active boundary rule. For
  instance R₁ can hide R_{n+1}(u)
  at the example now in part 3 §3.

Both repairs are local. Two is
still below B, so no score was
changed. Both high cutoffs exceed
J₀, and the needed low names are
active in the two passes. The
route through them is a path to
the parameter. It does not count
as an intermediate marked rule
in the numerical graph. Parts
1,3,4 now say this explicitly.
The final digests are respectively
`247b8ae5d67ec9b71e7ae69a5c86ff5074016c2fbfcee6cf910780f09d0da9aa`,
`adaab0fa9eb18b527d411e78f5e34a71edef43f6a35e0abd29fbe0a61b00445f`,
`88008cb051f984e6f5dc536a09f05433a49a2a0b02c4a0e95f12402e7bd71c1d`.

## Finite checks

See [commands and limits](../experiments/sole_uniform/README.md#first-returns-for-arbitrary-slots)
and the two outputs with all source
digests and Python version.

* [First run](../results/sole-uniform-exits.json)
  `c981e99ff4fba7d2680d1003f6365bd3321b77623cff5a94267304866851eb40`
  covers 489 trials and 1,956 rows.
  The first attempt to search both
  indices unrestricted reached
  the graph cap at (x x) (x y).
  That attempt was inconclusive.
  A ground question can keep growing
  the unrelated unary index forever.
  The final search removes the
  irrelevant low branches in each
  pass by the elementary index
  bound. All rows then agree.
* [Additional run](../results/sole-uniform-return-tails.json)
  `81b5aefeefcab42f66d922b948cf2273ee30ae9b90db7bf06b7a8748178acabf`
  covers 496 trials and 1,984
  further rows across all nine
  mixed bottom patterns. All agree.
  In 260 trials the two tables
  for the same letter differ.

A second reader checked the theorem
summary, examples, table code and
output digests. **PASS** on summary
`139d6a26a35efc4b429c8a1027849c617f664ea4b23302cba8f493eb42ded7e2`.
Spelled out the two types of bottom
pairs, now at
`a5eecb011823919ac80f21455e8d2dbeb656c33edf8acc380bd7000b79515539`.
These are checks of the calculations
with shared indexing and count
conventions. No complete word
implementation, Lean proof of this
new result or clean reproduction
is claimed.

The general one-letter question is
**open**. All 19 ties of the first
run were ties in both tables. Can
one separate the two highest rules
using the positions of their shared
targets?
