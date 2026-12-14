# A single letter defeats two tests

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `61c4dc580ce5ea2bb8b6a59eae730e3dbcfe0a5a` · [route](../notes/2026-12-14-sole-uniform-mirror-route.md)

## Independent mathematical reviews

* **PASS** for the [letter and separation](../notes/2026-12-14-sole-uniform-mirror.md)
  at SHA-256 `396fe3a7d36a05564cd1b8b1a1402d00644bed9ecb1e81efc44b0e0b37b1c6cb`.
  Both F choices have one and the same
  remaining candidate. The shared terms
  are literal with the designated square
  convention. The layers prevent even
  branching inspection from seeing a
  difference through any fixed depth,
  eventually. The longer tests use a
  ground zero and the exclusion of a
  high right return. With the reader's
  wording correction in §3, calling these
  candidate interventions, the hash is
  `bddbf76443e3526961fcac910c91edc6f1bfad54be282fb7134b2cf8d8acdebe`.
* A second reader gave **PASS** for
  [the distances](../notes/2026-12-14-sole-uniform-metric.md)
  at `8ee4b8edd024aafe4005275685a690f82bc587e72dbe45a0da0f814fa58d36ee`.
  Removing its final blank line gives
  `071e7c32ae1b662f347d6ab9855f78217f3a9ba808739096dc566bc3582967b4`.
  The three-choice layer bound works on all
  branches. Outside the specified subterms,
  rank increases on the ground are too
  expensive. With two nonstacks no new
  target can be introduced in unary.
  The differences agree across the targets
  at each large stage. They vary with i.

The results are ordinary proofs using the
earlier product, projection and slot
arguments. The distance result answers
the question in [the abstract obstruction](../notes/2026-12-14-sole-uniform-difference.md).
Constant displacements are indeed possible
in actual letters. The abstract undecidability
example still has no known realization here.
The [earlier depth counterexample](../notes/2026-12-14-sole-uniform-depth.md)
only excluded bounds from d and the offsets.
Even the whole syntax does not supply such
a bound on individual steps for the specified
test. The decision in this example instead
uses a run depending on i.

## Lean and finite evidence

A third reader checked [the standalone Lean file](../notes/SoleUniformMetric.lean)
at `5a17cf353ef23fea0d27c09a96e130d99fa7409c176c026ea9dcc4cae93d106a`
and the experiment. **PASS** for the
conditional rank argument and bounded
evidence. The three independent readings
were static. The writer ran these commands
from the repository root.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformMetric.lean
python3 experiments/sole_uniform/mirror.py
```

The first Lean draft had binder and
inequality errors. After repair, standard
maximum and subtraction lemmas used
propositional extensionality. The final
elementary comparisons avoid it. All four
printed dependencies were empty. No explicit
imports, proof holes or additional axioms.

* The indices a,b encode K(a+1,b).
  The maximum uses natural subtraction.
  The first coordinate shift gives exactly
  the rank in §3. The two positive transitions
  decrement that coordinate or swap and
  decrement. Either column has three possible
  successors besides low ranks.
* `Visits` starts at rank ≤m and assumes
  this successor relation and a cost of at
  least four on increases above m.
  `charge` gives 4ρ≤4m+k at accumulated
  cost k, hence `noShortcut` gives k>3i+10
  at either target. The extraction of visits,
  the cost assumption and all paths in
  the concrete products remain ordinary.

[Checks](../experiments/sole_uniform/README.md#one-letter-and-two-equal-differences)
on Python 3.12.4 gave [output](../results/sole-uniform-mirror.json)
SHA-256 `de9ffdce059056e8f4fe0f08b380a827ba18848ed02083d4c9deeebeb9ba40db`
with all twelve source hashes checked.
The script at `280af2145b70970db772df2964768b1d50c7e77dfa7e546c7d0540d4af0fccd1`
uses a separate route search and an explicit
replay on the same concrete products. They
are independent of the rank argument. An
earlier search capped at 90,000 nodes left
i=7 ground F to Y **UNKNOWN**. The complete
run found 31 for both costs. The recorded
44 distances are small controls. The 24
witness paths at larger indices test upper
bounds, and six observations test the longer
routes. None of these computations decides
an infinite family.

The unrestricted question remains **open**.
Can a bounded number of projections of
*whole runs* decide the remaining candidate
comparisons?
