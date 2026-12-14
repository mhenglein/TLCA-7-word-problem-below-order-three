# Large stack substitution in one variable

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `b5b915346d5623b54411179ca8f92a75e7e50574` · [route](../notes/2026-12-14-sole-uniform-marker-route.md)

## Ordinary proof and separate readings

The letter is P x y=x (y x V₂ … V_d)
with d≥3, with no further syntax or
growth conditions. In particular the
positive tie is allowed. The high
stack proof was developed with a
separate contributor working on the
ground interpretation. The following
readings were independent of that
construction.

* Two readers checked [finite observations](../notes/2026-12-14-sole-uniform-marker.md)
  at SHA-256 `74b3ef688d23d15a354f33b17c76ff07661f8a46e8ace2b8352d8eb84fc67842`,
  including one review focused on unary
  substitution. **PASS** on both applications.
  In the first operand cancellation the
  gap for a positive low stack can **equal**
  that of a nonstack. Even its last right
  sort can agree. A preliminary test
  based on just those observations was
  insufficient. The further comparisons
  at t=1, t=2 and t≥3 in §3 exclude
  the match. In the second operand on
  the ground the preceding right sort
  is decisive. For clarity explicitly
  keep r opaque in the fixed word
  calculations and bound all fixed
  formal prefix counts. With these
  edits and a link to the full ground
  result the hash is
  `8f7873d76daf2b9bcd77830153db0aeca3d45aaadf88dcecf8617ddd6c142632`.
* **PASS** by the first reader on the
  [lift lemma](../notes/2026-12-14-sole-uniform-lift.md)
  at `288fc3e97cb8363d03e80880a806ef7d44c9e5ebf6e627480951d155af495d1a`.
  The intermediate range is chosen from
  B before changing to B′. It excludes
  crossing that range with a nonpure
  opponent. In a raw comparison ignoring
  the first d projections at a surviving
  U₀ and using its parameter instead
  gives a strictly smaller witness.
  A surviving final Q also supplies a
  smaller parameter reduct. The count
  and offset comparisons permit unbounded
  differences. Nonraw openings specialize
  literally.
* **PASS** by the second reader on the
  [decoding argument](../notes/2026-12-14-sole-uniform-decode.md)
  at `b2908a06ad9e4f375da8743b9f93303b538af869d64249dcc406e959b74bd586`.
  The grammar only decodes a bare raw
  term when protected by its stated
  surroundings. The L case uses the
  first arrival at a raw root. Restoring
  a prefix does not add to the induction
  measure. At a surviving raw reduct use
  its actual index. The presentation of
  an opening of K was sharpened following
  the reader's comment. When its first
  product is a stack the second has a
  single prefix. If the third is a name
  it can be Q. Edited hash
  `d0def7449cb0db3e5c4d0051ed196b313fc140529f76f4917c1637f824966f22`.

For the final theorem we checked that
the symbolic computation produces two
admissible presentations, that B can be
taken after it, and that the lift only
uses the corresponding ground products.
The decoding yields weak conversion of
the original words. The converse is by
substitution. The hypotheses of [C121](../research/claims/C121.md)
permit free variables and apply with no
normalization promise. There is no appeal
to equality of infinite unfoldings.

## Lean and computation

The first reader also checked the conditional
Lean statements, the writer's log and the
finite controls. **PASS** for this scope.
The independent readings did not rebuild
or rerun the checks.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformLift.lean
python3 experiments/sole_uniform/lift.py
```

[Lean file](../notes/SoleUniformLift.lean)
at `26bc1e310038eb324fde6d8a2cf5aa6daef202b9e3a8c9358caa88407857c100`.
All four printed theorem dependencies
were empty. No explicit imports, added
axioms or proof holes.

* `aligned` and `locate` check the
  zero argument and the position of the
  raw event given a missing observation.
  The lag is d−1, w=d(B+2)−1 for the
  smaller test and similarly at B′ for
  the larger one. The fixed K test and
  the lengths of the runs are hypotheses.
* `lift` and `initial` check propagation
  through arbitrary smaller sizes, with
  C_B and C_{B′} as small and large.
  The middle predicate selects pure K
  roots in the intermediate range. The
  two conflicting situations must give
  the trace data and exclude an aligned
  raw event. The child relation includes
  the actual child, parameter, stripped
  or recovered obligations as needed.
  The growth and `descend` hypotheses
  are local. They require the product
  bounds and concrete reduction to
  smaller child witnesses. These facts,
  the trace data, negative shifts, raw
  comparisons, decoding and final theorem
  remain ordinary mathematics.

[Finite checks](../experiments/sole_uniform/README.md#specializing-a-symbolic-stack)
with Python 3.12.4 gave [output](../results/sole-uniform-lift.json)
SHA-256 `052ae725af0f00f3efba06569bf856f30d2d8075b8c54aadbb2e15eb6b1d7607`
from [the script](../experiments/sole_uniform/lift.py)
at `801e4b30fca9517a295d572e83ba67e18c691aba1e92a9c2924e63b21e0b0715`.
All six recorded source hashes matched.
The evaluator for symbolic products and
the ground calculation share body traversal
and the map on raw terms uses the eager
product. The calculation tests the claimed
syntax and paths on small cases. It does
not check all common reducts or a large
enough height for the theorem.

## Consequence and open question

For each fixed pair in one variable the
answers at large ground substitutions
stabilize at an **effective threshold**.
The answer there is exactly the answer
for the original open terms. The ground
truth value itself is still a word problem.
A bound on arbitrary witnesses in a moving
set of terms does not follow. The [general
one-letter problem](../research/questions/Q005.md)
is **open**. Can the same reflection be
proved for σ^N r in the unary argument
uniformly in r, or can one restrict the
tie comparisons to a finite set of tests
where the two results suffice?
