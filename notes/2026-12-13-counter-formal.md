# What the fixed counterexample proves in Lean

13 December 2026 · [A063](../research/approaches/A063.md)

The [ordinary proof](2026-12-13-counter.md) uses the four binary letters T,K,B,P. [Counter.Tree](../formal/FrontierResearch/Counter.lean) has exactly these leaves and one ordered binary fork. Its translation uses the original [Lambda.Mix](../formal/FrontierResearch/Lambda.lean). The letter t uses [Balance.T](../formal/FrontierResearch/Balance.lean), while p has the body (x x) ((y y) y). It differs from the atom called P in the reversal comparison. Each occurrence of c,h,v and the root abbreviates an application, never another atom in a proper body.

## Inequality

`Goes` uses [Origins.Path](../formal/FrontierResearch/Origins.lean) on translated trees. The lemma `Goes.steps` maps each directed path to the original lambda reductions. In particular `diagonal` and `off_diagonal` have different outputs at equal and strictly increasing indices. The literal trees are `iter h i`, and `growing` relates them to the stacks `g i`.

`separated` compares the two orbits with independent indices using normal forms and [Church-Rosser](../formal/FrontierResearch/ChurchRosser.lean). `state` identifies the iterates with those of the exact update program with zero extra outputs. `unequal` then applies [Orbit.Program.independent_mixed](../formal/FrontierResearch/Orbit.lean). No bound on the two counts is assumed.

## Failure of finite separation

[CounterTables.Table](../formal/FrontierResearch/CounterTables.lean) contains four arbitrary leaf states and an arbitrary operation on `Fin n`. There is no reduction-invariance field. `stages` constructs a path of [head steps](../formal/FrontierResearch/Head.lean). `stages_weak` gives the corresponding directed weak path independently. `same_state` uses a repeated leaf-subtree state to replace one literal occurrence. In `inseparable` the collision lemma of [FiniteBalance](../formal/FrontierResearch/FiniteBalance.lean) is applied to the sequence starting at index one. The two fixed words are unequal, yet for each table the theorem produces

- a head reduct x of the left word, also reached by weak steps,
- a word y reducing weakly to the right word,
- identical computed states for x and y.

The controls `unchanged_control` and `altered_control` check the difference between replacing by an identical word and replacing by the second iterate at index one. They do not assume a collision at any prescribed indices.

## Which negative proofs are excluded?

`no_separator` excludes one regular language accepting the left conversion class and rejecting the right. `no_barrier` needs only acceptance of the initial left word and closure along left head moves, with rejection of every word equal to the right. This stronger statement yields `no_trace_table` and `no_two_table` for the two existing negative proof systems.

`Column` concerns just that fixed right input. For every closed word over the four letters, membership of the corresponding pair must be read by a predicate on its left state. There is no restriction on open words. In a program carrying variable names, the empty-list tags on these closed trees give such states. A two-name table also yields such a column. This last identification with program syntax is explained in the ordinary proof. The Lean implications are stated for all tables satisfying the column condition. A local two-name relation on the finite alphabet extends to all words by assigning false to the predicates outside the alphabet and variable range. Every premise at an in-range conclusion stays in range. For a shared-name program use the same extension only on atoms, retaining all variable indices.

`witnesses` gives actual failure relations for both systems without a finite-table requirement. The inequality is true. The obstruction is specific to how one tries to represent its proof.

## Three names

The further theorem `no_three_table` has the same single-column hypothesis. It uses [Three.Blocks.first and Three.mixed_iff](../formal/FrontierResearch/Three.lean). The three-test rule uses no head premise outside the chosen four-letter alphabet on this argument. The closed pairs automatically lie in the required domain.

Lean quantifies over deterministic tables. The extension to nondeterministic finite tree automata uses the ordinary set-of-states construction outside Lean.
