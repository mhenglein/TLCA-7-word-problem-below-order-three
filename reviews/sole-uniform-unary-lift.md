# Review of unary substitution at a long prefix

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `22c3678eeac5bf93fc979bda7d129ceaa342972b` · [route](../notes/2026-12-14-sole-uniform-unary-lift-route.md)

## Ordinary proof

For P x y=x (y x V₂ … V_d), d≥3, under
a **fixed finite ground restriction** and
all unary equations the reduction in
one variable works for all sufficiently
large N and all rigid parameters r.
The same K equations must be used before
and after the substitution. The finite
bound on stack, K and Q includes all
retained definitions and is enlarged to
cover both inputs. Prefix and U,Z,S
indices on r are unrestricted. No
normalization hypothesis occurs.

Independent static readings were made
on the following SHA-256 versions.

* [Definitions and estimates](../notes/2026-12-14-sole-uniform-unary-lift.md)
  at `54f7ba669588148bb822a668e2876df43f2e19d887e363a8612345ee46885dcb`.
  **PASS** on all four sections. At the
  last U step the shifted Z index is
  still the U index. No further increase
  is needed on the left walk. Made the
  inert H case of the substitution map
  explicit at the reader's suggestion.
  Final hash `e480f13bca5929be93e85df7567ac1c29c1943e97729428f3f11678993a44d4d`.
* [Separation and exclusion of returns](../notes/2026-12-14-sole-uniform-unary-return.md)
  at `244a533db2d25ca1a7596996e9b01e0770017cc61f43aa8201c595978e92e824`.
  **PASS** by a second reader, conditional
  on the estimates. A surviving Z supplies
  a proper parameter reduct. The secondary
  test at N−2 uses at most four right
  choices in all. Even the latest W in
  the recognition argument would reach
  r at least d steps before the later test.
* [Recovery from an actual common reduct](../notes/2026-12-14-sole-uniform-unary-equal.md)
  at `2a65b9084cd3a38b5f5fc82b7ecd1deaa0748d68350d28cd4231b007f31aff6e`.
  **PASS** by the second reader with
  one indexing correction in §4. From
  H_t(a) to r the distance is dt. From
  its left child u the distance to the
  predecessor is dt−2, to r it is dt−1.
  The draft had used the latter for the
  predecessor too. Corrected the sentence,
  rechecked its use in the earlier-arrival
  exclusion and tested both offsets in
  the evaluator. Final hash
  `17c46bc8fc42ee1ffb89953fce42c5e7bd9274dc0b01129521a177b9ed67ad37`.

The positive stack and nonstack cases
need a separate comparison after the
first measurement. A common prefix
length or even matching first left
distance is insufficient. The guard
on a large S or Z protects against an
arbitrary representative escaping
into a right child with an unbounded
new index. The proof only bounds pure
subterms in the symbolic argument.
Thus the [many exceptions to cancellation](../notes/2026-12-14-sole-uniform-cancel.md)
pose no contradiction.

## Checked scope

A third reader checked the two sources
below and the logs independently without
rerunning them. **PASS** within their scope.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformUnary.lean
python3 experiments/sole_uniform/unary_lift.py
```

[Lean](../notes/SoleUniformUnary.lean)
at `4fb8a1a54a84ae73e81b3a423df4fc82dfb51d16bb096dc0e040cab31e08f2ab`
reported empty axiom dependencies for
all five printed theorems. No imports
beyond the prelude, new axioms or holes.
The first attempt used invalid binders
and a reserved name. After correction
a library arithmetic proof used standard
axioms. Replaced it by arithmetic on
natural numbers using induction.

* `noReturn` proves the graph argument
  of part two §2. Ordinary presentations
  give a derivation by left descent at
  names, allowing a right deviation there
  only into a small class. At U use such
  a step also at the intermediate spine
  positions. The marked path is allowed
  to go left even where a right turn is
  possible. This stronger version works
  by following that path directly in the
  ordinary derivation.
* `guardBound` takes n=N−2 and checks the
  arithmetic of the secondary test. The
  constructions of the two derivations
  on actual classes, the observation
  bounds, the exclusion of the guard and
  both other parts of the proof remain
  ordinary mathematics.

[Python 3.12.4 controls](../experiments/sole_uniform/unary_lift.py)
at `b066d069e2af7488b3df8edd7760effe82481048336d02499faf5cc52af32847`
gave [output](../results/sole-uniform-unary-lift.json)
`540f63d2c81a0ffbd9f29e7bde247f2bb9dfcef44673b977566499b78a99891a`.
All seven source hashes agreed. See the
[commands and counts](../experiments/sole_uniform/README.md#specializing-a-high-nonstack).
These test products, literal specialization
and paths for small N, sharing the basic
representation and some traversal. In
particular at N=2 and t=1 the product in
the predecessor formula uses Q₀. Only
the product identity is tested there.
The exclusions in §§3–4 of part three and
the asymptotic argument are not checked
by this experiment.

## Next question

Both substitutions now reflect full
equality at effective heights within the
respective hypotheses. Can the remaining
possible changes of row be tested this
way without presupposing the equality
decision itself? The general [one-letter
question](../research/questions/Q005.md)
is **open**.
