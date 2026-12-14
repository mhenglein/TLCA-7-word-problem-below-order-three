# Checking the unrestricted position of pure combs

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · base `6a6d09492d3b31bcf8a60fc13714bba525a045c7`

Three read-only contributors checked disjoint parts of
the ordinary argument. The reader of the last part also
checked the scope of a separate Lean step.

* [Finite comparison](../notes/2026-12-14-sole-uniform-projection.md)
  at `73dc36090e2b717b0aa88ba09f211748645dfe9a6b2d9edee39002345ce34abb`,
  **PASS**. The larger finite set of bases handles a unary
  deflection to the right. Nonbase arguments follow the
  syntactic path. The bound in tags includes a partial
  first frame and a stop exactly at the bound. Closure
  removes every unknown equality test.
* [Concrete decision](../notes/2026-12-14-sole-uniform-second-comb.md)
  at `4d3d726d70b1bba1e8fc5580f9de56754514f5ee9f9a44976d2e8c1b6f1bbde8`,
  §§1–4 and interface **PASS**. The small minimum survives
  both transitions. No large extraction can use that case.
  The path through K(i,u) and E_{i−1} fits the next set
  even at u=1 and reaches F_{i+C−1}. The second product
  of c_m uses m prefixes inside A*, giving the C−1
  allowance. Clarified at p+v=0,1 when no positive Z
  results.
* §§5–7 **PASS** at the same hash. This includes the
  long-layer count near the end of the left child's path,
  the ground sibling in b and projection at returns under
  the proof ceiling. The reader pointed out that H_{j−1}(a)
  can already be stripped at arrival, for example through
  Q₀ at j=C=2. Clarified that the route removes a prefix
  only if still present. Both changes are in
  `f16331c57850b126d799e17a21bdfbe15aad0a2e841c4b70dd37359322e482fa`.

## Readback of the abstract prefix test

[Standalone source](../notes/SoleUniformPrefixes.lean)
at SHA-256 `3426eae78e029b342f5aa0494f998377d62fed5b0e0794de85951532bc54f84a`.
Run from the repository root with Lean 4.33.1.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformPrefixes.lean
```

The writer ran the check. An initial use of a reserved
word as a theorem name failed to parse. After renaming,
**PASS**. The reader checked the source and log. There
are no explicit imports, proof holes or new axioms.
`concat` and `repeatWalk` have no axiom dependencies.
`periodic`, `repeatedTail`, `ground` and `exclude`
use only propext and Quot.sound.

Use rigid classes for the type, identity at stops,
and observation zero at a stop or a stack on the right.
The hypothesis EventuallyBounded asks for an eventual
bound for each starting class using the same number P.
The periodic bound and its use after a repeated position
are internal. For `ground` the chosen class after t steps
must have bounded counts starting at zero. In `exclude`
the connection from the right child to the left takes
len=λ(m) steps and both remaining paths reach the same
class. Use k=dm−1. At s>B the required large observation
is among positions s−B through s−1 inclusive. No
decidability of the quotient or equality test is used.

The existence of the concrete quotient, uniform numerical
bounds, actual paths and decision remain ordinary arguments.
The file is outside the shared audit inventory.
[Controls](../experiments/sole_uniform/README.md#a-pure-second-y-comb)
are bounded computations. The general
[one-letter question](../research/questions/Q005.md)
remains open.
