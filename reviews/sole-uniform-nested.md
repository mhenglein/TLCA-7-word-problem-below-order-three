# Reviewing arbitrary y y

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](../notes/2026-12-14-sole-uniform-nested-route.md) · [proof](../notes/2026-12-14-sole-uniform-nested.md) · base `c0c8caf5f1d5e2fe8b60b2677b12885b8e3ab58a`

Two independent read-only reviews at proof SHA-256
`9a4cfa71a476c1899d0eeafe68e0f2bc75c12422f4db2e6d54d0faacffcc417d`
gave **PASS** for the ordinary argument under its cited
dependencies, with the following clarifications.

* The first reader checked the product interface, left
  traces, extraction and backward cost in §§1–3. The
  argument uses a terminal K for each new small or
  diagonal occurrence. To reach the required unbalanced
  literal without opening another K, a layer on a rigid
  input must expose an intact copy of that input. Thus
  one step per layer suffices for the lower bound. A
  positive stack from a pure X comb **exits** only as
  a whole argument. Internal numerals in the comb feed
  zero operators.
* The second reader checked the two weight formulas,
  rise transfer, exact witnesses and stage closures
  in §§4–6. The off-diagonal inequality is for p>1.
  At E₂ with V₂=y (x y), K(2,3) of weight 3 occurs.
  The separate E estimate applies here. This example
  has a direct check in the recorded run.
* Both readers requested explicit dispatch of all-leaf
  lists at d≥3. The earlier decision applies there
  and h≥1 in the new argument. The proof incorporates
  these three changes. They leave the bounds and
  conclusions unchanged.

The [bounded checks](../experiments/sole_uniform/README.md#arbitrary-nesting-of-y-y)
test actual products separately from numerical records
and distinguish the high-index summary from the DAG
controls. They include the zero-floor counterexample
to a stronger test and the limits of the first runs.
The decision relies on the ordinary
[finite comparison](../notes/2026-12-14-sole-uniform-projection.md)
and the [shortest-path lemma](sole-uniform-shortest.md).
Lean checks the abstract descent under hypotheses.
This proof of the concrete hypotheses is informal.

**Next question.** Can a unary name for the entire
last H layer handle nested x x as well? At present
the mixed induction excludes (x x) y. This matters
even when there is no y y anywhere else.
