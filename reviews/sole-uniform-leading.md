# Review of the single earlier slot

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-leading-route.md) · base `692a3f002d30e9b29da9112b10519dc24e59d743`

[The decision](../notes/2026-12-14-sole-uniform-leading.md)
now requires only that a suffix
of the arguments after y consist
of leaves and contain both letters.
The [previous decision](sole-uniform-prefixed.md)
required two earlier arguments.
The new case is ordinary mathematics.
In particular the cutoff still uses
a proof by existence of a plateau.

## Readings

For right combs a separate reader
checked the possible index increases.
There is a simpler sufficient split.
A nonleaf right comb at the sole
earlier slot gives just one bottom
in A. A mixed bottom is covered by
the one-orientation theorem, an
equal bottom by the bounded test.

For the other trees the two argument
orders were developed separately.
The proof for final x was supplied
by an independent approach. Different
readers checked each written proof.

* [Final y](../notes/2026-12-14-sole-uniform-leading-inject.md)
  SHA-256 `b29ff99978e71f8ddcc35b018f75b2a96af4885f767d3f0deacfe6d16ca41ec9`
  **PASS**. In §3 the first x
  operator on a rigid input gives
  a J with that input as left child.
  Inferring a height decrease just
  from this exposure would fail.
  The proof takes a smallest B
  representative and compares the
  next children. The earlier uses of
  X need only a nonzero second argument
  or an ordinary positive prefix
  on the first. The reader checked
  all cases and offsets.
* [Final x](../notes/2026-12-14-sole-uniform-leading-reverse.md)
  `8735f231b77ce22d57b87487627200f0dc160c02630bdd8dc00ac9858fb34ac7`
  **PASS**. The induction uses the
  actual common reduct at positive
  stacks. At zero the length on a
  rigid template is nondecreasing
  in the argument length. Clarified
  the convention of retaining the
  initial representatives in the
  height induction. Final digest
  `c5f563abfe33eab4b975bc1e0fa590e2eb6d0ecb310195457de1b5a682e618b6`.
* [Projection and transfer](../notes/2026-12-14-sole-uniform-leading-project.md)
  `3019b91bd6f64b5e76aef353333de043d15495d53d57c3c1020d385e21d4185a`
  **PASS** in two readings assuming
  the preceding results. Checked
  the positive stack at symbolic
  operands, both rightmost leaves
  in the return test, disjointness
  before recognition, the predicate
  at the larger ceiling, the s+1
  cost at a B proof, the single
  lowering and the final translation
  even at d=3.

## Evidence and limits

Run `python3 experiments/sole_uniform/leading.py`.
[Python 3.12.4](../experiments/sole_uniform/leading.py)
`ab7ae7e722235dacc2318c02ce4a36ec7fd283af950784659df5806a42e51cc0`.
[Output](../results/sole-uniform-leading.json)
`db8ac5ac29d4fdb6b336b8734c3468e706148fc13ae85edfada1083698918249`.
The [bounds](../experiments/sole_uniform/README.md#just-one-earlier-slot)
give 61,440 openings and 684 competing
counts. All 3,840 zero and 9,600
positive comparisons with a forced
nonstack opponent gave differing
observations. A missed observation
within the search limits would have
stopped the run without deciding
the pair. No new Lean decision or
fresh reproduction is claimed.

The unrestricted [one-letter
problem](../research/questions/Q005.md)
is **open**. Can we keep the two
observations when additional nonleaf
arguments follow the two leaves?
