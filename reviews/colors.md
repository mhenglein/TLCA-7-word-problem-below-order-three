# Review of the two projections in Lean

13 December 2026 · [issue 74](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/74) · [source reviewed](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/513110090512064aa877b2cd14ed1bcd472a92cb/formal/FrontierResearch/Colors.lean) · verdict **pass**

A fresh read-only agent inspected the declarations, dependencies and audit inventory at 5131100. This is the integrator's account of that review. The reader did not run a build. The [earlier mathematical readers](states.md) separately checked the counterexample.

- Lines 8 to 10 use two proper binary atoms and ordinary application. Lines 15 to 35 prove semantic inequality by applying both words to the same three variables. The projections return different variables, which admit no proof of equality. The existence of a blocker follows from the reverse direction of `Traces.blocked_iff`. This rules out a vacuous obstruction.
- Lines 42 to 71 force a simultaneous shift, then arbitrary distance and arbitrary offset. Both uses of the split after probing are valid. The fresh variable cannot fail against itself.
- Lines 73 to 105 use a repeated value on the positive tail. The right variable remains fully available. Thus even a nonperiodic left labeling by finitely many states is impossible. No equality law for operations on states enters this proof.
- The five new declarations match the source inventory. The audit permits the specified subsets of `propext`, `Quot.sound` and `Classical.choice`. No admitted theorem or hidden premise was found.

The reader checked the substitution bad(a,j) = F(a,c(j)) from a finite table. The integrator also checked extension by false outside the atom alphabet. The [claim](../research/claims/C021.md) distinguishes this corollary from the Lean quantifiers. The reviewer stressed that the theorem leaves open any method which keeps unbounded index information or uses a different representation. No dissent remains.
