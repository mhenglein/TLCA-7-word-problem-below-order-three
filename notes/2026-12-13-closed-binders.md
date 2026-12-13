# Arbitrary binary bodies with a first argument

13 December 2026 · [A014](../research/approaches/A014.md) · ordinary proof candidate

**Theorem.** There is a terminating test for unrestricted βη equality of any two closed expressions in the grammar

    G ::= U | G G | B G

where U ranges over all proper unary atoms and B over all proper binary atoms. In an input tree every binary leaf must be the left child of an application. There is no restriction on how often or where either argument occurs in its body. The test permits an arbitrary mixture of different atoms and divergent arguments.

For example let W x y = x y y, M x = x x and Ω = M M. The expression W Ω compiles to the unary definition λy.Ω y y. The argument Ω has no normal form. For A x y = x y the expression A Ω compiles to λy.Ω y and the test removes this last binder. Indeed A Ω ≡ Ω. Weak evaluation of a unary definition as a new atom would miss that equality. The words W and W W do not meet the input condition.

## 1. Unary definitions

Process the two inputs together, smaller subexpressions first. Keep unary letters aᵢ with definitions

    aᵢ = λz.Cᵢ[z].

Each Cᵢ is an application tree with leaves z or earlier letters. It may omit z. It need not normalize. A letter expands to its lambda definition with all earlier letters expanded. A proper unary atom gives one such letter. An ordinary application combines the two compiled trees. For B t, where B x y = b[x,y], use a new definition λz.b[T,z] with T the compiled closed tree for t. This is one β step after expansion. The finite translation preserves conversion in both directions by transitivity and congruence.

Equivalently, the method below works on lambda terms in which every abstraction is closed. For such terms, name abstractions from the inside out. A nested abstraction cannot depend on an outer variable. Hence each definition has the required form. Open variables may also occur outside all abstractions.

A tree over a list is a finite nonempty application tree. Each leaf is one letter of the list or one of the explicitly allowed free variables. A variable is an inert leaf with no rule. Expansion replaces each letter by its closed lambda definition and leaves free variables alone. The list of both inputs uses fresh names for all local binders. In a body Cᵢ[z] the only possible free variable is z.

First ignore λ conversion and give every letter the rule aᵢ t → Cᵢ[t] in application contexts. Call these steps weak. We will decide weak conversion for any such finite list, even on trees with extra free variables. Later we will choose which definitions to keep, so that weak conversion on the resulting alphabet exactly reflects full βη conversion.

## 2. A finite test for reaching a letter

Use a flat ordered set of possible results, with bottom ⊥ below each letter and no order between different letters. An input variable has result ⊥ and a letter has itself. Store for each letter a monotone table dᵢ from this set to itself. To evaluate an application, if the left result is ⊥ return ⊥. If it is aᵢ, apply dᵢ to the right result. In the following equations write h for evaluation with the current tables and an indicated value for z.

    Start all entries at ⊥.
    Replace all entries simultaneously by dᵢ′(v) = h(Cᵢ[z], z ↦ v).
    Stop when unchanged.

Evaluation is monotone in both the variable values and the tables. At an application, a nonbottom left result cannot change and its table is monotone. Induction gives the assertion and shows that each replacement preserves monotonicity. Thus these iterations ascend from bottom, and every entry changes at most once. Use h for the final evaluation.

**Head lemma.** A tree t weakly reduces to aᵢ exactly when h(t) = aᵢ.

Write d⁰ for the initial tables, dⁿ⁺¹ for the replacement using dⁿ and hⁿ for evaluation using dⁿ. To prove h(t) = aᵢ implies a reduction, let every expression realize ⊥ and let an expression realize a letter if it weakly reduces to it. Induct on n to show every entry dᵢⁿ(v) is realized by aᵢ t whenever t realizes v. This holds at n = 0 since every entry is ⊥.

For tables satisfying that property, evaluation is realized by any tree after replacing its variables by realizers of their assigned values. Prove this by tree induction, reducing the left child to its letter when the application result is nonbottom. In particular Cᵢ[t] realizes hⁿ(Cᵢ[z], z ↦ v). Prefix its finite reduction, when required, by the step aᵢ t → Cᵢ[t]. This verifies the property at n+1. Tree induction at the final iteration supplies an actual finite reduction for every nonbottom answer. A solution of the table equations without this construction would not suffice.

Conversely, at the fixed point every weak step preserves h by substitution, the defining equations and compositionality. This proves completeness.

In particular a bottom result cannot be replaced by a letter using weak conversions. A variable and Ω both give bottom, but they must still be distinguished.

## 3. Preserve the expressions below bottom

A value is a letter or an inert tree. The inert trees are variables, symbols Xᵢⱼ for those pairs with dᵢ(aⱼ) = ⊥, and pairs [v,w] with v inert and w any value. Read Xᵢⱼ back as aᵢ aⱼ and a pair as application. The head of a readback is its letter or ⊥ according to this division. Each Xᵢⱼ is a separate symbol, even for two nonterminating computations.

Define an operation ⋆ on values.

- An inert v gives v ⋆ w = [v,w].
- For aᵢ ⋆ aⱼ return the table letter if present, otherwise Xᵢⱼ.
- For aᵢ ⋆ v with v inert use Eᵢ[z] with v substituted for z as a literal tree. Here Eᵢ[z] is the evaluation of Cᵢ[z] by ⋆ with the variable z treated as inert.

The templates Eᵢ are computed in order. When both j and k are below i, any letter returned by dⱼ(aₖ) is indexed below i. Indeed a weak reduct can use only the original letters and earlier ones. The same observation and induction keep every letter and every index in Eᵢ below i. Thus the third clause only calls earlier templates during this construction. Substituting inert values preserves the value grammar.

Write e(t) for evaluation by ⋆. By induction its result is a letter precisely when h(t) is that letter. In the inert-argument clause this follows from the already computed Eᵢ at z ↦ ⊥. Evaluation commutes literally with substitution of inert values for variables. It suffices to check ⋆. The left and right kinds do not change, and plugging an inert tree into a fixed template commutes with replacement in that tree. The template hole is local to that template.

Impose the finite ground equations

    Xᵢⱼ = e(Cᵢ[aⱼ])      if dᵢ(aⱼ) = ⊥.

Only form these equations after computing all templates. In Cᵢ[aⱼ] the injected aⱼ may be a later letter and may itself be in operator position. Its template is already available. The right side is closed and inert by the head lemma. Use ordinary congruence for the pair constructor. This is decidable by finite ground congruence closure. Include all subterms of the equations and the two query values, treating the free variables as additional constants. Merge the given equalities and every two listed pairs with equal child classes until stable.

For completeness, interpret each listed class by a distinct leaf. A pair of class leaves yields the class of its listed instance if one exists. Otherwise retain a new pair on the two interpreted children. The same rule retains every pair with a non-leaf child. Stability makes the result unique. This algebra satisfies all equations and distinguishes unmerged listed terms. Each merge is sound by congruence. The argument works in the ordinary unrestricted tree algebra.

The sort of a valid value is a specific letter or the common inert sort. Replacing one side of an equation by the other preserves validity and this sort. At the replacement site both are inert. At a surrounding pair this keeps the left child inert and the pair inert. No replacement is possible at a letter. The same argument applies to an equation X = [X,X]. We never try to unfold such an equation to a normal tree.

**Weak comparison lemma.** Two trees are weakly convertible exactly when their values are congruent.

First, each tree is weakly convertible to the readback of its value. To check one application of ⋆, inert pairing and a pair represented by Xᵢⱼ are literal. A table letter uses the head lemma. For an inert argument, the readback of Eᵢ is convertible to Cᵢ[z] by tree induction with the earlier clauses. Substitute the inert readback for z and use aᵢ's rule. This induction proceeds in increasing i for the templates and then by tree size for arbitrary expressions. Therefore every ground equation is valid on readback. Pair congruence gives the same for every equality between valid values.

Conversely ⋆ respects the ground congruence. No equation can change a letter or turn an inert value into a letter. For an inert left child use pairing, and for a letter on an inert argument use its fixed template. Letter pairs have no choices. A weak root step on an inert argument thus preserves the value by the substitution property. On a letter argument it uses the corresponding equation or the head lemma on Cᵢ[aⱼ]. More explicitly, when e(t) = aⱼ, evaluating Cᵢ[t] is identical to evaluating Cᵢ[aⱼ], by compositionality. This proves invariance in all contexts and finishes the weak comparison.

## 4. Catch every η collapse

We now add definitions one at a time. Replace all previously discarded letters in a new definition by their chosen older trees. Keep the following two invariants for the retained letters.

1. Distinct retained letters are inequivalent under full βη conversion.
2. Along every forward βη path from a standalone expanded retained letter, every contraction is strictly below its outer binder. In particular every reduct is an abstraction.

These hold for an empty list. Given them, the weak test already decides **full** conversion on trees over that list and free variables. Here is the proof.

In any forward reduct of an expanded tree, stop at the first abstraction on each branch. Treat it as one leaf. We claim each such leaf is a reduct of an expanded retained letter. Its label is unique by invariant 1. Replacing it by its label yields a tree weakly convertible to the original tree. Prove this assertion by induction on the list length and then on the reduction path. Initially the leaves are exactly the variables and the expanded letters. A step inside a leaf preserves its label by invariant 2.

A contextual application of the letter to an argument requires a separate case. An outside β redex has function a reduct λz.D of some aᵢ. Every step from the expanded letter to this abstraction was below its binder. This uses the full strength of invariant 2, since an η contraction could in principle expose another abstraction. Hence D is a reduct of the expanded Cᵢ[z]. The shorter-list induction gives its decomposition and weak conversion to Cᵢ[z].

Choose z fresh for the whole argument. In D every abstraction leaf supplied by the shorter-list induction is closed. Substitution changes only variable leaves. The unchanged abstraction leaves therefore keep their labels. The inserted copies of the argument bring their own labelled leaves by the path induction, even when some labels are newer than aᵢ. No new abstraction can straddle these trees, since their other nodes are applications. On labels this is precisely substitution of the labelled argument. Weak conversion is stable under such substitution, so the result represents the required weak step followed by weak conversion. The surrounding applications preserve it. An η redex can only be at or inside an abstraction leaf. This proves the assertion under invariant 2.

A common forward reduct now gives the same labelled tree on both paths. By [βη Church-Rosser](../formal/FrontierResearch/ChurchRosser.lean) this proves reflection of full conversion. The other implication follows since each weak contraction expands to β steps.

For the new definition λz.C[z], test the following possibilities using the older list only.

- For each retained aⱼ compare C[z] with Cⱼ[z] by the open weak test. On equality replace the definition by aⱼ.
- Compute e(C[z]). If it is [v,z] with v inert and z absent from v, replace the definition by the readback of v.

Both replacements are valid by the older comparison, abstraction congruence and η. For the second test the readback of [v,z] is the readback of v applied to z, and this readback of v has no free z. If neither succeeds, retain the new letter. The first test guarantees invariant 1, since equivalent abstractions give equivalent applications to a fresh z.

Suppose a first root η contraction becomes possible from this retained definition. The body must have reduced to V z with z absent from V. Apply the older decomposition to that body. The labelled tree is W z, with W closed, and is weakly convertible to C[z]. Closedness follows because an abstraction leaf is closed and labelling preserves external free variables.

If e(W) is a letter aⱼ, then W is weakly convertible to aⱼ, so the first test would have succeeded. Otherwise e(W z) is [e(W),z]. The ground equations are closed. Starting at [e(W),z], a replacement cannot occur at the root or on the right because either position contains the free z. A replacement on the left preserves inertness and has no z on either side. Induction over the finite chain of replacements, in either direction, keeps the exact shape [v,z] with v inert and z absent from v. Thus e(C[z]) itself must have the shape [v,z] with v inert and z absent from v. The second test would have succeeded. This contradiction proves invariant 2 and completes the induction.

## 5. Termination and boundary

The list is finite. The construction rebuilds only finite tables and finite equation sets. Processing the next letter uses tests on shorter lists and no reduction search. After eliminating redundant definitions the final weak test therefore decides full conversion. No complexity bound is claimed.

The procedure is related to the finite tables and ground equations in [Statman, CMU 88-32](../sources/bibliography.md). Here a definition may have redexes, even ones with no normal form, and the last step addresses η. This is an ordinary argument. It has no Lean verification and no claim of priority.

A bare B passed as an argument is outside the grammar. For example K = λx y.x cannot be a letter with a closed inner abstraction. In fact a term all of whose abstractions are closed cannot be convertible to K. The property is preserved by β and η contraction, and K is already normal. So the present translation cannot merely assign every bare binary a word of this kind. A decision procedure for arbitrary mixtures remains missing.
