# Many distinct exceptional classes

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · base `6959c3de861656cba09a5025f2739fd5bacc92ee` · [route](../notes/2026-12-14-sole-uniform-cancel-route.md)

**FAIL** for the conjectured fixed finite set of
ground siblings, even modulo equality. Consequently
the proof planned with a finite set of exceptions
does not go through. There is a direct obstruction
to cancellation for all these templates. No result
on the remaining orbit tests of that plan is used.

One independent review of the first argument at
SHA-256 `f309b243986bd4c081f4540c294be388da532904202fbfaa25708b994c519df3`
confirmed the p−1−k distinct classes obtained
by iterating the square. The reader pointed out
an additional class already at p=2,k=0 and
suggested using the second map J(J(r,r),r).
The statement now gives a lower bound explicitly.

A second reader checked the revised
[proof](../notes/2026-12-14-sole-uniform-cancel.md)
at `2443e94ca792b5015620dec6efe04ded8e98366d6ffdadc326a801847b976d67`
and the [Lean source](../notes/SoleUniformCancel.lean)
at `57eec826b5b0cc7dc7085daf9da0a9b19b5564c06864d3adb587be7a87677228`.
**PASS** for the exponential bound in one
opening of one fixed letter. The designated
y y supplies the seed while ordinary x x is
needed for the other context. At D the right
child has a positive prefix, excluding a
square. At the seed the exposed children
differ, also excluding a square. The extra
seed exclusion uses both facts. The offsets
and failure of the F part test were checked.

## Lean scope

Run from the repository root with Lean v4.33.1.

```sh
LEAN_NUM_THREADS=1 lean +leanprover/lean4:v4.33.1 -j1 notes/SoleUniformCancel.lean
```

The first containment induction decreased
the opening index too, giving a type mismatch.
The repaired proof fixes the opening and
descends through available layers. After that
repair the proof was strengthened to two
choices of child. All nine printed axiom sets
were empty. The reader inspected the source
and writer's log. No explicit imports, new
axioms or proof holes.

* `seed`, `descend`, `layers`, `lower` and
  `both` prove the two literal occurrences
  from local containment for V₃,V₄,V₅, the
  shift for two nonstacks, the rigid head
  and the zero-prefix product. The Lean p
  in `both` is the opening index minus two.
* `noSquare`, `injective`, `singleton` and
  `fails` use projection, symmetry, transitivity,
  congruence and seed and hole exclusions.
  Existence of a solution uses reflexivity
  for actual equality. Product facts, the
  relation's meaning and counting bit strings
  are ordinary arguments.

[Finite controls](../experiments/sole_uniform/README.md#exceptional-parameters-in-a-single-opening)
on Python 3.12.4 gave two identical outputs,
SHA-256 `2029b53ca957344e401530d46e7f03bc40a08e1ee00e71699efd7a5b86fb91e8`.
The counterexample concerns arbitrary subterm
comparisons. Its pairs carry no high labels
in the template. Does the problem persist
on paths carrying a maximal label?
