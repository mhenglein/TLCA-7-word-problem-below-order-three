# A complete table for weak normalization with one nonerasing binary atom

13 December 2026 · [A056](../research/approaches/A056.md) · ordinary mathematical argument

Fix any binary P x y = b[x,y] in which both x and y occur. The input is any finite nonempty application tree over P. A weak step replaces a saturated P by its body, anywhere. Write S₀ = P and Sᵢ₊₁ = P Sᵢ. These are all the possible weak normal forms by [C002](../research/claims/C002.md).

**Theorem.** The following table decides weak normalization, including failure, uniformly in b. A leaf has index 0. At each application of a tree of index i to one of index j, use Fᵢ(j) below. An undefined child or an undefined entry makes the result undefined. A result n means that the tree reduces to Sₙ. Undefined means that it has no weak normal form.

The notation aᵏ t means k copies of a nested as operators around t, so a² t = a (a t). Call b a right comb when every operator is a leaf, equivalently when it reads a₁ (a₂ (… (aₖ z)…)) with aᵢ,z in {x,y}. The last leaf z need not be y.

Always use F₀(j) = j + 1. For i ≥ 1 use the following disjoint cases. Every entry not specified is undefined.

| Body | Defined entries with i ≥ 1 |
| --- | --- |
| Not a right comb | None |
| xᵏ y, k ≥ 1 | Fᵢ(j) = j + kⁱ for all j |
| y x | Fᵢ(j) = i − j for i > j, and j − i + 1 otherwise |
| xʳ (y x), r ≥ 1 | F₁(0) = r + 1 and F₁(1) = 2r + 1 |
| yᵏ x, k ≥ 2 | Fᵢ(0) = i − 1 + k |
| yʳ (x y), r ≥ 1 | Fᵢ(0) = 1 + ri |
| All remaining right combs of k operators | F₁(0) = k |

**Example.** Put P x y = x (y x). Here S₁ S₁ reduces to S₃. But S₂ S₀ has no weak normal form. The first step on S₂ S₀ gives S₁ (P S₁) = S₁ S₂. Its next step gives P (S₂ P), so the starting word has reappeared below a prefix. The proof below excludes every alternative normalization as well.

## 1. Exact evaluation by finite derivations

Start with the rule F₀(j) = j + 1. To derive Fₘ₊₁(n), evaluate b bottom up with x assigned m and y assigned n. Each fork needs its own derivation of F on the obtained pair. The result at the root is the answer. Only finite derivations count. Two finite derivations of the same entry give the same result, by matching their subcomputations from the leaves upwards, using induction on derivation height. This is a definition of a partial function. We still have to compute its domain.

A derivation of Fᵢ(j) = k gives a reduction Sᵢ Sⱼ →* Sₖ. The base case is literal. Otherwise contract once at the root and use the smaller derivations inside b, proceeding from the leaves upwards. By induction on the input, each computed index is therefore reached.

**Strict substitution.** Assign partial values to x and y and evaluate a body by the partial table F, with a fork undefined as soon as either child is undefined. Substituting actual words for the leaves and then evaluating gives the same partial answer as assigning their partial answers at the outset. This holds for either single leaf. At a fork it holds for both children by induction, so it holds for their application by the definition of evaluation. Furthermore, if a leaf with undefined value occurs anywhere, its value propagates to the root. Indeed on a path from that occurrence each parent is a fork with an undefined child. Thus a body using both variables fails if either assigned value is undefined. This is an assertion about the defined evaluation function. We have yet to conclude that arbitrary weak reductions preserve it.

Conversely the partial evaluation of a word, with undefined propagated, is invariant under weak steps. For a redex P U V with both operand values m,n defined, the two evaluations are precisely the defining rule for Fₘ₊₁(n), including the possibility that no finite derivation exists. If either value is undefined, both sides are undefined since b contains both variables. This argument lifts through application. It deals in particular with a step made before evaluating a duplicated operand. Each Sₖ has value k. This proves the theorem once the table is justified.

## 2. A fork used as an operator

Any defined value at an application is positive. For instance, a weak step on P preserves an application at the redex root since the body has both leaves. Thus no application reduces to the bare atom.

If b contains a subtree (L M) N, a finite derivation of any Fᵢ(j) with i > 0 would use a strictly smaller derivation with positive first index at this subtree. Its operator L M has positive value. A least-height derivation is impossible. This is the first row.

For later use, if b has at least three leaves then Fᵢ(j) ≥ i+j+1 whenever defined. A contraction deletes one P and keeps at least one extra copy of a nonempty operand beyond the two originals. Hence it never decreases the count of P. Compare the counts in Sᵢ Sⱼ and Sₖ.

## 3. When every operator is a leaf

In computing Fₘ₊₁(n) for a right comb, start with m or n according to z and act from right to left by Fₘ at each x and Fₙ at each y.

If all operators are x, the last leaf must be y. Then Fₘ₊₁ is the k-fold iterate of Fₘ. Induction starting with successor gives the second row. For y x we have Fₘ₊₁(n) = Fₙ(m). This decreases the sum by one. Two steps cancel a positive unit from both inputs when both are positive. The boundary values give the third row.

Suppose now there are k ≥ 2 operators, including a y. If some y operator is not the innermost one, or if the last leaf is y, then **no** Fᵢ(j) with i,j both positive can have a finite derivation. A y operator acts as Fⱼ on a positive input, either the preceding application result or j itself. A derivation of minimum height among positive pairs would contain a shorter one.

The only case not covered by this reasoning has a single y operator in the innermost position and last leaf x. Write b = xʳ (y x), r ≥ 1. Here

    Fₘ₊₁(n) = Fₘʳ(Fₙ(m)),

where the superscript on F counts iteration. Direct substitution gives the two entries of row four. Suppose a finite derivation exists with first index at least two or first index one and second index at least two. Choose one of least height among these entries.

* If m ≥ 1 then Fₙ(m) ≥ n+m+1 ≥ 2. The first use of Fₘ on this result already belongs to the excluded set, a shorter derivation.
* If m = 0 and n ≥ 2, the inner Fₙ(0) already belongs to it.

Thus there are no other positive-first-index entries in this case.

It remains to decide Fₘ₊₁(0) for the cases with no positive pairs. For m = 0 we have k successive applications of F₀ to zero and get k. For m > 0 each x operator must act on zero, since a positive pair is impossible. If there is no x operator, the last leaf is x, giving m+k. If there is an x operator it must be unique, innermost and acting on a final y. This gives b = yʳ (x y) and Fₘ₊₁(0) = Fₘ(0)+r, as stated. All remaining cases fail for m > 0.

## 4. Connection with the lambda question

Every undefined input has an infinite weak reduction. Indeed every reduct is still undefined and has a redex. Each weak step translates to two β contractions. Since P uses both arguments, its translation and all terms generated here are in the nonerasing lambda calculus, in which each abstraction uses its variable. This property is preserved by capture-avoiding β contraction. An infinite β path therefore rules out β and βη normal forms by the [normalization results](../sources/bibliography.md#nonerasing-reduction-and-normal-forms). Such a word cannot be βη-convertible to **any** normalizing partner by Church-Rosser.

For example the first row implies that a non-stack over that P has no βη normal form. On the other hand, even a stack can fail to normalize in lambda calculus. With P x y = (x x) y, S₁ is weakly normal but P is η-convertible to λx.x x. Thus S₁ agrees with the familiar self-application that contracts to itself. There can even be two different weak normalization outcomes at full equality. With this same P,

    S₂ = P S₁ ≡ (λx.x x) S₁ ≡ S₁ S₁.

The left word is a weak normal form. The right one has no weak normal form by the first row. Neither has a lambda normal form. Thus unequal definedness is insufficient for deciding comparison of two divergent lambda terms.

The classification concerns the fixed P used throughout each tree. With different atoms a stack needs to retain their identities, and a single integer no longer describes the result of a product. The invariant of Section 1 still applies to partial evaluation by actual stacks, using the body of the top atom and the two remaining stacks. No computable domain for that general recursion is asserted here.
