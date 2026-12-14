# Checking descent without a return test

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [proof](../notes/2026-12-14-sole-uniform-shortest.md) · [Lean](../notes/SoleUniformShortest.lean)

An independent read-only mathematical reader checked the
argument at SHA-256
`a4d0b7ba23b624015d52c34bd01a8959abb3b7609a37d72da40b60cd680cd963`.
**PASS** for the single-symbol lemma. The reader supplied
the example now in §5 and checked the applicability to
the second pure comb at positive rise and the ordered
stages of C142. A match to a later rule is ruled out
because **both** terms stay in the next set. After
taking a shortest path over all starts in the current set,
entry to a parameter would leave a shorter example.
For simultaneous assignment of two different symbols
one still has to check the uniformity of path lengths.
No such general result is asserted.

The same reader then checked the new standalone source at
`64c35f6ebd6fb509231feace726475336fb92a98aa908b54b879ac2c003d7174`
and read the log. **PASS** for the abstract interpretation.
Run from the repository root with Lean 4.33.1.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformShortest.lean
```

The writer ran the check. Initial attempts failed on
binder types and conversion of ≤k to <k+1. The final
source compiles. The four printed axiom sets for
transport, shorten, lift and descent are empty. Those
of instantiate and fromTemplate contain only propext.
There are no explicit imports, proof holes or new axioms.
This source is outside the shared audit inventory.

* Path records length, a prescribed last index and a
  bound on indices before the end. A return to k can
  be on a different term. Step is any relation with
  the required forward projection property on matches.
* Templates uses a bare hole or a proper context, which
  can be ground. Its hypotheses require the same index
  and a common successor context under substitution
  until the hole is reached. Factorization supplies a
  parameter in the current set. The formal path on
  an inert argument establishes Exit using fromTemplate.
  For a single constant the uniform condition follows
  directly from literal identity of the start.
* The Lean proof shortens any attempted walk under the
  hypothesis of a wrong representative. Strong induction
  on length avoids choosing a minimum explicitly.
  Downward induction follows the finite-ceiling argument
  of [C143](../research/claims/C143.md), with different
  hypotheses at each step.

The actual equations, syntax and exposure laws, projection
of congruence, set closures, endpoint absence and chosen
occurrence, and inertness above each ceiling must be
supplied. Extending from finite ceilings to all proofs,
deleting rules and deciding the comparison are ordinary
arguments.
