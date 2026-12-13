# Four proof rules for the entire alphabet

13 December 2026 · [A022](../research/approaches/A022.md) · ordinary argument

Take A x y = x y and I x = x. To compare A and I, try both on a fresh variable u. Only I u takes a head step. We are left with A u against u. Try both on a fresh v. The first side steps to u v, and now the corresponding variables match. No new combinator was needed.

**Theorem.** The lambda translations of any two open applicative words over all proper unary and binary atoms are βη-convertible exactly when the following comparison has a **finite** proof. This includes all closed inputs of [TLCA 7](../research/problem.md), with arbitrary erasure, duplication, partial applications and divergent terms. Proof search is finitely branching. The theorem gives no bound on the search.

A **head step** contracts the leftmost atom if it has enough arguments, keeping any further arguments in order. Write a word as h U₁ ... Uₖ by following left children. A variable h gives no step. For an atom h of arity r ≤ k substitute its first r arguments in its body and reattach the rest. Write **ready** if h is an atom with k < r. Thus a ready word is a unary atom, a binary atom or a binary atom with one argument. A ready word need not have a normal form.

## 1. The rules

Write J(M,N) for derivability. To prove one pair, take any of the following options.

1. **Variable.** Finish if both words are the same variable.
2. **Split.** For F U against G V prove both J(F,G) and J(U,V).
3. **Step.** Take one head step on either side and prove the resulting pair.
4. **Open.** When at least one side is ready, prove J(M z,N z) with z a fresh variable.

Use the same fresh variable on both sides. A fixed choice up to renaming suffices. Indeed, induction on a proof shows that a bijection of variable names preserves every rule and the proof height. A head step uses the same atom, a split keeps its children and a fresh variable stays fresh. In a particular opening, swap any two eligible fresh choices throughout its premise proof. This fixes the pair before opening. Repeat from the root down to impose the chosen convention. There are no other rules. In particular there is no transitivity rule and no step in an argument before splitting. All atoms in any proof occur in the original pair. A saturated body contains only the supplied arguments.

Each rule is sound. A head step is one or two β steps in a context. Splitting uses congruence. Opening uses congruence under λz followed by η on both sides. This last rule is the classical [ζ rule](../sources/bibliography.md#extensional-equality-on-a-restricted-alphabet) with a restriction. The usual translation back by bracket abstraction can introduce a ternary combinator. The proof below never uses one.

**Head steps and arguments.** If M steps to M′, then M z steps to M′ z. The first r arguments at the head are unchanged. Conversely, if M is not ready then any step on M z arises this way. A variable head cannot step, and in the remaining case the atom already had at least r arguments. No head step introduces a new free variable.

**Opening lemma.** If J(M z,N z) for fresh z, then J(M,N), even without the readiness assumption.

Induct on the given finite proof. If either M or N is ready, use rule 4. Otherwise neither M z nor N z is ready. Appending one argument to a word with variable head keeps that head. Appending to a saturated atom keeps it saturated. The last rule therefore cannot be opening, and the two applications cannot be variables. A split already proves J(M,N). A head step must be a step of M or N with z reattached, since the original head was already saturated. Its result has no new free variables. Apply induction to the premise, then use the same step before appending z. This proves the lemma.

## 2. Following a word through lambda reductions

To handle an arbitrary reduction order, use a second finite proof, a **trace** M ⊩ T. On the left M is an open word. On the right T is an untyped lambda term up to bound names. Use capture-avoiding substitution. These are all the ways to form a trace.

| Conclusion | Premises |
| --- | --- |
| x ⊩ x | x is a variable |
| M N ⊩ T U | M ⊩ T and N ⊩ U |
| M ⊩ T | M takes a head step to N and N ⊩ T |
| M ⊩ λz.T | M z ⊩ T, with z fresh for M |
| M ⊩ T | M z ⊩ T z, with z fresh for M and T |

The last two rules handle a binder and its possible disappearance. Rename temporary variables fresh in each use. A bijective renaming preserves every rule and proof size by inspection. Thus temporary variables may also be chosen outside any additional finite set. For the fourth rule rename the binder as well.

Each word has a trace to its translation. Proceed by induction on the word. Use the application and variable rules directly. For an atom open its one or two binders. The fully supplied atom takes a head step to the body on these fresh variables. That tree traces to itself by applications and variables.

**Substitution.** If M ⊩ T and N ⊩ U, then M[x := N] ⊩ T[x := U]. On the left replace just the variable leaves labelled x. An atom is one leaf and its defining body stays fixed. On the right use capture-avoiding substitution. Induct on the first trace. At x use the second trace. Other variables stay fixed. Applications use both hypotheses. Head steps survive substitution, since the contracted head is an atom and substitution into a body acts on its arguments. In the last two rules first rename z away from x and all free variables in N and U. Substitute into the premise and reapply the rule.

**Preservation.** For each trace M ⊩ T prove both statements together by induction on the trace.

- If T contracts once by β or η anywhere to T′, then M ⊩ T′.
- If T = λx.V, then M x ⊩ V, with x chosen fresh for M.

A variable has no contraction. A leading head step on the word side simply prefixes the trace obtained by induction. For the second assertion prefix the head step with x reattached.

For an application F G ⊩ S U, a step in either child uses the first assertion for that child. At a root β step put S = λx.V with x fresh. The second assertion for F gives F x ⊩ V. Substitute G ⊩ U for x. This yields F G ⊩ V[x := U], as required.

For the binder rule the second assertion is its premise. A step under the binder uses the first assertion on that premise. A root η step has the form λz.T z → T with z absent from T. The premise is M z ⊩ T z, exactly what the last trace rule needs.

For the last rule, a step in T can be taken in T z. Apply the first assertion to the premise and reapply the rule. A contraction cannot introduce a new free variable. For the second assertion take T = λx.V and rename its binder to the fresh z of the premise. Contract the application (λz.V) z at the root of that premise, writing V in the renamed convention. The first assertion on the smaller trace gives M z ⊩ V. This is the required second assertion.

It follows by induction on the number of contractions that a word has a trace to **every** forward βη reduct of its translation.

## 3. Comparing two traces

If M ⊩ T and N ⊩ T then J(M,N). Give each variable trace weight zero. Give the last trace rule weight two plus its premise. Give each other rule weight one plus the sum of its premises. Induct on the sum of both trace weights.

Look at the outermost rule of each trace. If either uses a head step there, remove it, use induction and apply rule 3. If either uses the rule dropping z at its root, rename z fresh for both histories. Its premise traces M z to T z, say. The other trace gives N z ⊩ T z by application to z ⊩ z. The first weight drops by two and the second grows by only one. By induction J(M z,N z). Apply the opening lemma. The same argument works in the other order.

Otherwise the root of T determines both last rules.

- A variable requires that same variable on both sides.
- An application gives two pairs of shorter traces, one for each child. Use induction and split.
- An abstraction gives two shorter traces at its body after choosing the same fresh binder. Use induction and the opening lemma.

Now if the translations are convertible, [βη Church-Rosser](../formal/FrontierResearch/ChurchRosser.lean) gives a common forward reduct. Section 2 supplies traces to that same term and this argument removes it. This proves completeness.

Consequently the least congruence containing the saturated equations and closed under unrestricted fresh-variable opening is exactly J. Indeed every rule of J is valid in that congruence, using the head equation in its left application context. Conversely full conversion is such a congruence. This corollary does not require a separate substitution axiom.

## 4. What remains to decide

A fair search by proof height halts on every equal pair. Up to variable names there are at most four alternatives at a node, counting the two choices of a head step separately. Opening and stepping cannot both apply on the same side. An unequal pair can generate an infinite search even if repeated pairs are stored.

For example let P x = x x x, D x = x x, L₀ = P P, Lₖ₊₁ = Lₖ P and R = D D. No J(Lₖ,R) has a finite proof. The only possible split would require J(P,D), impossible by soundness and the two different βη normal forms. Neither side is ready. The head steps give the next pair or the very same pair. Induction on proof height excludes all k simultaneously. By completeness the translations of the closed starting pair (L₀,R) are unequal, but its head steps generate infinitely many different literal pairs.

More generally, a relation F on pairs certifies failure of J if each pair in it meets the following conditions.

1. It is not a pair of the same variable.
2. For a split, at least one child pair is in F.
3. Every available head step on either side gives a pair in F.
4. If opening is available, the opened pair is in F. Fix a deterministic fresh choice throughout the proof search.

Induction on any alleged finite proof excludes a pair in F. Conversely the set of all failures satisfies these conditions, directly by the rules. For the example take every (Lₖ,R) and the following finite set, where z is the first fresh variable and v the next. Take all bijective renamings of the rows, or work modulo those renamings as in Section 1. Each row lists a pair, then an optional failing split. The extra obligations from steps and opening occur elsewhere in the table.

| Left | Right | Failing split |
| --- | --- | --- |
| P | D | |
| P z | D z | P, D |
| z z z | D z | z z, D |
| P z | z z | P, z |
| z z z | z z | z z, z |
| z z | D | |
| z z v | D v | z z, D |
| z z v | v v | z z, v |
| P | z | |
| P v | z v | P, z |
| v v v | z v | v v, z |
| z z | z | |
| z z | v | |
| v v | z | |

For instance z z against D opens to z z v against D v. Splitting returns the previous pair, but contraction on the right also requires z z v against v v. Its left children fail immediately.

This gives the remaining question in an exact form. Is there a computably enumerable family of sound failure certificates covering **every** unequal closed pair? If so, search for a proof and for a certificate in parallel. Here a certificate may be any finite witness with an effective and sound verification, including a checked computation of a proved decision algorithm. In this broad sense the condition is also necessary. A total decision algorithm need not produce a finite relation F of the special form above. The abstract set of failures just described supplies no effective enumeration. Finite total application tables cannot separate even I and K while satisfying their equations. In a finite table x ↦ K x would be injective and hence onto, making every element act as a constant. I then forces the table to have a single element.

The example concerns the literal search, and the table argument concerns total finite models. Neither excludes other terminating procedures. No solution of the decision question is asserted.

## 5. Opening depth cannot have a constant bound

Count the maximum number of uses of Open on any branch of a proof. A reader in [issue 64](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/64) proposed the following family. Use only I, A and the first projection K.

    M₀ = I,           N₀ = A I,
    Mᵢ₊₁ = A (K Mᵢ),   Nᵢ₊₁ = K Nᵢ.

Each pair is convertible, since A T converts to T. Every proof of J(Mᵢ,Nᵢ) needs opening depth at least i+1. Merely counting the steps in the displayed proof strategy would not suffice. A proof can split after just one side steps, or open again before the other side steps.

Here is a lower bound valid in every such interleaving. Allow right words of the grammar

    G ::= variable | I | K | A | K G | A I | G variable.

It is closed under taking children, appending a variable and head steps. For the latter, K returns its first argument, I consumes a variable, and A applies its first argument, either I or a variable, to a variable. Keep any trailing variables. All Nᵢ belong to G.

On the left take either Mᵢ or K Mᵢ followed by k separate variables. Define an integer weight

    w(Mᵢ with k variables)   = i + 1 − k,
    w(K Mᵢ with k variables) = i + 1 − max(k−1,0).

Induct on any J proof against a right word in G. We show its opening depth is at least this weight. Nonpositive weights are immediate. At positive weight the left word is never a variable. A right step preserves the weight. Opening lowers it by at most one. For a left step from Mᵢ₊₁ we have k ≥ 1. Its result is K Mᵢ with k variables, of the same weight. A step from K Mᵢ with k ≥ 1 gives Mᵢ with k−1 variables, again of the same weight. M₀ cannot step at positive weight.

For a split with k ≥ 1, keep the premise on left children. Deleting the last variable cannot decrease the weight. At k = 0, a split of K Mᵢ gives a premise on right children with Mᵢ, still of the same weight. A split of M₀ is impossible. Finally a split of A (K Mᵢ) cannot succeed. The right application is K G, A I or G z for a variable z. The respective splits would force A equal to K, K Mᵢ equal to I, or K Mᵢ equal to z. All are impossible by soundness. A and K have different normal forms. Applying the second alleged equality to a fresh variable would equate the closed Mᵢ to that variable. The third would already equate a closed term to a variable. Church-Rosser excludes both.

Taking k = 0 gives the claimed bound. It concerns this literal system. The example does not rule out simplification of A or a bound computed from the input. In particular it places no bound on the number of simultaneously live variables in a different algorithm.
