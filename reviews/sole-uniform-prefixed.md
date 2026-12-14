# Review of the projection with a possible prefix

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-prefixed-route.md) · base `7ff522a2802605605e14cda18fcdb89b6d924965`

## Scope

[The decision](../notes/2026-12-14-sole-uniform-prefixed.md)
allows **any** two or more arbitrary
arguments before a list of leaves
containing both x and y. Before
this change [the repetition
proof](sole-uniform-repeat.md) still
required a nonleaf operator in the
first of two arbitrary slots.
The [negative projection control](sole-uniform-layer.md)
continues to hold. One of the two
choices has to change in the prefixed
case. These are ordinary proofs.

## Independent review

An independent approach to the case
of one copy of final y supplied the
mixed comparison via the rigid
argument and the idea of choosing
the observation on classes at the
larger ceiling. The written proof
also handles repeated copies and
the opposite order. Another reader
checked both parts separately.

* [Injectivity](../notes/2026-12-14-sole-uniform-prefixed-inject.md)
  SHA-256 `e477139ad343648aff15f28c99ad6626308d589f1fe564d72a05e48a1cd0481e`.
  **PASS** in both orders, for one,
  two and more final copies, including
  the two separate systems. Only F
  and the earlier copies are needed
  on inactive layers. Clarified that
  a prefix on a stack can itself be
  a positive stack. Final digest
  `f726eb13bdc985837d2f32da641a9218369181c7a71459ac784947505ca6100c`.
* [Changing the projection](../notes/2026-12-14-sole-uniform-prefixed-project.md)
  `b51c7599512dfd4788d0339170b4586826032bc2313ef8cccc670727e84a8723`.
  **PASS** with a wording correction.
  The claim on lists in §§4–5
  applies to **exceptional** lists
  only. A D₀ in G can come from
  an ordinary symbolic outcome.
  Included the reader's example
  with V₁=V₂=y. The only cases
  needing the chain reconstruction
  are D₁,D₂ in G and D₀,D₁ in U.
  The choice at H+1 acts consistently
  on representatives modulo H. The
  constant 0 still decreases height.
  Final digest
  `41ed33547090e2a014157a51800d8cdb488d4187dddb9295cc236f3fc7bfab12`.

## Checks

Run `python3 experiments/sole_uniform/prefixed.py`.
[Source](../experiments/sole_uniform/prefixed.py)
`06f587268f192d31ebe4866670e6e482fd0370c6ffe59cb5661512eb8a79e8cd`.
[Python 3.12.4 result](../results/sole-uniform-prefixed.json)
`9b16c484543ef03147682c70724af8959594c86550ffc2824be9d713cb7d1794`
records both helper digests. See
[bounds](../experiments/sole_uniform/README.md#a-prefix-before-the-mixed-leaf-list).
Of 105,840 evaluations, 4,608 had
a prefix at C. Of the 3,600 forced
opponents of ordinary shape, 2,304
had final x and 1,296 final y.
Each failed a necessary comparison
within four observations. This checks
the literal formulas and mixed
obstruction on these data. The
cutoff proof covers arbitrary levels
and proofs. No fresh reproduction
or new Lean decision is claimed.

## Next question

With just one earlier slot, can a
positive stack at the first product
still be handled? The [general
problem](../research/questions/Q005.md)
remains **open**.
