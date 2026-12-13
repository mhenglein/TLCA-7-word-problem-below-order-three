# A disjunction of two word equalities

13 December 2026 · [A034](../research/approaches/A034.md) · ordinary proof

Write ≡ for βη conversion of the lambda translations. **Given any four mixed words p,q,r,s, one can effectively construct two words that are equivalent exactly when p ≡ q or r ≡ s.** The construction introduces no free variables. On closed inputs this is one instance of the original TLCA problem. On open inputs it commutes with substituting arbitrary words for variables.

For comparison, conjunction is immediate. Put D x = x x and Ω = D D. Every forward βη step on Ω reproduces Ω. Thus Ω p r ≡ Ω q s exactly when p ≡ q and r ≡ s. Every reduct still has that left spine, with the two arguments reduced independently. Use [Church-Rosser](../formal/FrontierResearch/ChurchRosser.lean) for necessity and congruence for sufficiency.

## 1. A closed expression for the label

Use I x = x and define

    T(p,r) = Ω p r I.

The same argument gives T(p,r) ≡ T(q,s) exactly when both components agree. Indeed every reduct has the form Ω p′ r′ I with independent reducts p′,r′. At a common reduct the two first components therefore have a common reduct, as do the two second components. We need the final I to distinguish labels from the trees containing them.

Recall the [three-name construction](2026-12-13-passive.md). Its atoms Y x y = y (x x y), L x y = x (y y) and B x y = (x y) (x y) give g = Y Y L and h = Y Y B. Trees there have leaves h t or B h t. We now allow any label t of the form T(p,r) in place of the variable-headed labels in that argument. We must justify this change for arbitrary, possibly divergent, components.

Say a word stays unready if it is unready after every finite sequence of head steps, including the empty sequence. Every label stays unready, since its only head step reproduces it. Every tree stays unready since the only head step changes or doubles its first leaf.

**No word w that stays unready is equivalent to I.** Otherwise, for a fresh variable z, w z ≡ z. Every head step of w z acts on w, preserving the extra argument. No such successor is ready or a lone variable. In the [four rules](2026-12-13-extensional.md) a comparison with z can therefore only take a step on the left. This would require an infinite proof.

**No label is equivalent to a tree.** In a finite proof the two step options preserve the two classes and probing is unavailable. A split would require I equivalent to the right child of the tree. That child is a label at a leaf and a tree at a fork, both excluded above. The variable rule cannot apply. This argument works in either order by symmetry of ≡.

In particular, splitting a label against a leaf compares I with a label. Splitting two leaves instead compares their two labels and can succeed. These are the only changes needed in the tree lemma. At two leaves use the right premise comparing the two labels, whatever their components. At two forks use both premises. At a mismatched split the right premise would compare a label with a tree. The rules for the outside g are unchanged. This proves that the three-label test in Section 4 of the earlier note works also for the new labels.

## 2. One gate

Take

    a = T(p,r),    b = T(q,r),    c = T(p,s).

For a list of eight labels write H for the complete depth-three application tree with each label t replaced by h t, in the listed order. Output the pair

    g H(c,b,a,a,c,b,c,c),     g H(c,a,b,b,c,a,c,c).

The [shift test](2026-12-13-passive.md#4-the-example) gives equality exactly when two of a,b,c are equivalent. The three possibilities are respectively p ≡ q, r ≡ s, or both. This proves both directions. No binder or new atom is placed inside an atom body. The label and tree are built entirely by application outside the five fixed proper atoms Y,L,B,D,I.

If A x y = x y and F x y = y, then A ≡ I by η and K ≢ F for K x y = x by their different βη normal forms. The gate on (A,I) and (K,F) therefore has equal outputs. On (K,F) and (F,K) the outputs are unequal. This conclusion uses full βη even though the two recursive operations use weak steps.

The gate has fixed size apart from its four inputs, which may be copied. A balanced binary tree of gates realizes any finite nonempty disjunction with polynomial growth in the number and total size of the original comparisons. Indeed the sum of the two output sizes is at most a constant plus 16 times the sum of the four input sizes. At height at most ⌈log₂ m⌉ for m comparisons each input and each added gate contributes at most 16^⌈log₂ m⌉ times its original contribution. No sharing of subtrees is assumed.

## 3. Arbitrarily many necessary names in the larger class

Take n ≥ 2 distinct variables z₁,…,zₙ and form the disjunction of zᵢ ≡ zⱼ over all i < j. For a single comparison use the pair itself. Denote the resulting words by Uₙ and Vₙ. For **every** assignment of open words wᵢ,

    Uₙ[wᵢ/zᵢ] ≡ Vₙ[wᵢ/zᵢ]   iff   wᵢ ≡ wⱼ for some i < j.

This follows by induction on the fixed construction, since substitution commutes with the gate and the equivalence holds for arbitrary inputs. In particular Uₙ ≢ Vₙ but **every noninjective assignment of their n variables to variable names gives equality**. Distinct variable names are distinct normal forms. Taking n one larger than any proposed positive bound defeats testing all assignments to that many names.

Before substitution these are application trees over individual variables and the four closed pieces g,h,Ω,I. None weakly reduces to a right stack of binary atoms. The first two have the infinite prefix behavior proved in the earlier note, Ω loops and I is a bare unary. Thus all names remain outside ready subwords in every weak reduct, by the literal tree argument in [C026](../research/claims/C026.md). This refutes every fixed bound on this relabeling test, even in that class.

The conclusion has two limits. First, we have not shown that the constructed open pairs are forced on comparisons of closed inputs. Second, [a shared-name program](2026-12-13-names.md) may compare names before forgetting them. A noninjective renaming can change such a test even when neither name is in the final state. Also the bound in [Q002](../research/questions/Q002.md) can depend on the input. This proof gives no lower bound on slots for one fixed pair. Encoding an unbounded search would need a further argument.
