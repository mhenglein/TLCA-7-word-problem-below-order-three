# Review of the two distances and the obstruction

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · base `2e1e803c5a3f310ee8aee78db070c3fec65fb761`

The [argument](../notes/2026-12-14-sole-uniform-difference.md)
derives from a separate search for falsifiers of
a two-symbol version of the shortest-path lemma.
Two independent readers checked the written proof at
`e370e7d684dff6f97287a0a1e62e6bdbb7b715d0722c82d28b0651995a63b6eb`.

* **PASS** on §§1–3,5. Taking the last matched
  vertex still in the stage rules out entering
  its own argument. The continuation on the other
  side is formal because entering the original
  parameter leaves a strictly shorter walk from
  the stage. Computing the two distances presumes
  effective projected steps, recognizable higher
  roots and promised paths. It does not check the
  all-stage hypothesis. The reductions use a
  bounded machine test in each rule. The paths
  and distance difference one are unaffected by
  the outcome of the test.
* **PASS** on §4 under assignment of every active
  constant. The required hypothesis is preservation
  at **all** low exposable roots. This is now
  explicit. If an unassigned permanent rule were
  exempt, a→J(b,d) with b→J(d,d) at stage one
  could create a new equality at stage zero with
  T₀ the subterms of a and J(J(d,d),d). There
  was no unresolved class to charge. The event
  argument uses the counting idea of the
  [earlier issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/439)
  without invoking a theorem about its particular
  letters. Only the eventual bound and its
  threshold are nonuniform.

## Reading back the kernel statement

The writer checked [SoleUniformDifference.lean](../notes/SoleUniformDifference.lean)
at SHA-256 `b8d8b1ee7eb31dcffe1b08601ac2280c23a5f40238bb04590449e2e47dc608be`
with no explicit imports, using Lean 4.33.1.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformDifference.lean
```

A further reader verified the statement and proof
against §§3,5 and read the axiom output. **PASS**
for the abstract query equivalence. The ground
constructors are d, J, A and B. Conv is exactly
closure of the displayed rules by equivalence and
J congruence. No machine hypothesis is assumed.
Data provides arbitrary next and test functions.
Red allows finite opening and constructor descent.
Diamond and transitivity give a common reduct
from any conversion. The general converse is
not needed. On a failed test, drop extracts a
strictly smaller common reduct for the next
query. OfHit, spelled `ofHit` in the source,
constructs conversion from any finite hit.
Thus `query` proves both implications at every
index. The reported dependencies for drop,
finiteHit and query are propext only. The other
six printed declarations are axiom-free. There
are no proof holes or new axioms. This standalone
file is outside the shared audit inventory.

The machine instantiations, positive orbits in §5,
width, shortest distances, uniformity and the
undecidability conclusions remain ordinary proofs.
These abstract rules do not provide a reduction
to the one-letter word problem. For that problem
the specific form of each stage is crucial.
