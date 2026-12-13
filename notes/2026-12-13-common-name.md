# A single name for a whole word

13 December 2026 · [A031](../research/approaches/A031.md) · ordinary proof

Let B x y = (x y) (x y), K x y = x and D = K B a. Start from the closed word B (K B). Supply distinct variables a and b in order. We can obtain

    B (K B) a  →  D D  →  B D
    B D b      →  (D b) (D b)  →*  (B b) (B b).

The last line shows where the older name a disappears. To see **two different names at ready occurrences simultaneously**, instead use C x y = (x x) (x y), start with B (K C), and now put E = K C a. Then

    B (K C) a  →  E E  →  C E
    C E b      →  (E E) (E b)  →*  (C E) (C b).

Both C E and C b are ready. One contains a and the other b. Contracting the last E gives (C C) (C b). Only b remains. Thus a bound on the literal names before choosing a reduct would be false.

**Theorem.** Start from any closed mixed input. In any order one may contract saturated atoms anywhere, pass to either child of an application, rename free variables by any function and apply to any variable. For each resulting word w there exist a single name i and a finite weak reduction w →* v such that

> In **every** further weak reduct of v, **every** ready subword has no free variable other than i.

This includes v itself. A ready subword is an atom or a bare binary with one argument. All names are allowed in the rest of the term. We prove a more concrete description of v. Either it uses only i, or it is an application tree over individual variables and words on i that cannot reduce to a stack of binary atoms.

## 1. Two families

Say T(s) if s weakly reduces to a nonempty right-associated stack of bare binary atoms. For example T(C (B K)) holds. A stack is closed. T passes backwards through a weak step, and T(s) is equivalent to T(B s) for every binary B, since the only possible reductions in B s are in s.

For each i use these two families.

- Sᵢ consists of all words with **some** weak reduct using no variable other than i.
- Pᵢ consists of application trees whose leaves are individual variables of **any** name, or words in Sᵢ that lack T. A single leaf is a tree.

Both are closed under application. For Sᵢ reduce both children independently. For Pᵢ form a fork. Both permit removing an outer bare binary prefix. For Sᵢ use the behavior of B s above. For Pᵢ the expression B s cannot be a fork in the decomposition. Its left subtree would have to be the bare B, which has T and cannot be a Pᵢ leaf. Thus B s must be a leaf in Sᵢ lacking T. So s also belongs to Sᵢ and lacks T.

Both families are closed under weak steps. For Sᵢ join the step with the witnessing reduction by [open weak confluence](../formal/FrontierResearch/WeakOpen.lean). Further reductions introduce no variable. For Pᵢ a step within a leaf preserves the leaf condition. At a fork, steps in a child follow by induction. At a unary root redex the result is a tree of copies of the right child. At a binary root redex (B x) y, use the prefix removal property on the left child. The result is a tree over x and y, even with erasure and duplication.

Neither a Pᵢ leaf nor a Pᵢ fork can be a bare binary atom. In fact all Pᵢ words lack T by the [open origin argument](2026-12-13-ready.md#1-two-properties-of-words). Under an arbitrary variable renaming f, Sᵢ maps into S_{f(i)} and Pᵢ into P_{f(i)}. Rename each witnessing reduction. An absence of T is preserved since any path to a stack on the renamed tree lifts at exactly the same positions on the original tree. Identifying variables cannot create a saturated atom. See [the step lifting proof](../formal/FrontierResearch/ReadyBound.lean).

## 2. The invariant

At **every** application x y require one of the following, with the choice allowed to depend on the application.

1. For some i both x and y belong to Sᵢ.
2. For some i both x and y belong to Pᵢ.

All closed words satisfy the condition. Selecting a child and renaming variables preserve it. At an application the whole word belongs to the chosen family by closure. A word with no application belongs to some Sᵢ as well.

To append a variable j, if T(w) holds then w has a closed reduct and w and j both belong to Sⱼ. Otherwise w belongs to some Pᵢ. Indeed, even if the family just obtained was Sᵢ, w qualifies as a leaf of Pᵢ because T(w) fails. Every j belongs to Pᵢ. Thus the new application meets the requirement without changing w.

A step inside a child preserves the requirement at the root by forward closure of both families. Apply induction inside the child. For a root contraction, use the family at the root. At a unary redex it contains the sole argument. At a binary redex it contains B x and y, hence also x. Every newly formed subtree belongs to this same family by closure under application, so every new application has two children in it. Applications internal to copies of the arguments already satisfy the requirement. This completes the induction.

## 3. One reduction, then every continuation

For w in Sᵢ take a witnessing reduct. The variable condition then holds throughout all later reductions, even outside ready occurrences.

For w in Pᵢ take one leaf decomposition. Independently reduce each nonvariable leaf to use only i. These reduced leaves still lack T. Let Lᵢ consist of application trees over individual variables and words that **literally** use only i and lack T. We have reached some v in Lᵢ. The proof of closure under prefix removal and weak steps for Pᵢ works word for word for Lᵢ, using that weak steps introduce no names. No Lᵢ tree can be a bare binary atom. In any such decomposition a ready subword cannot be formed at a fork, since that would require a bare binary as the entire left child. Thus every ready occurrence lies inside one of the nonvariable leaves, and there only i is allowed. This proves the theorem with the same i for all further paths.

A search may look for a reduction to a word using just one name. The second case involves **absence** of a reduction to a stack. This argument gives no terminating method to recognize that absence. The result asserts existence. It does not replace arbitrary βη conversion by weak reduction or imply that a bounded number of names suffices for a failure certificate.
