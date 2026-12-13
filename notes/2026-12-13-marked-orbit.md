# A marked failure survives every nonerasing context

13 December 2026 · [A043](../research/approaches/A043.md) · ordinary proof

Write E for the [one-word test](2026-12-13-two.md) on words with variables 0 and 1. A 1 is allowed. A 0 must become irrelevant. By [the marking theorem](../formal/FrontierResearch/Erasure.lean), E(w) holds if and only if the lambda translation of w is βη-convertible to that of w with every variable replaced by 1. This is the case d = 1, since marking for that name fixes this alphabet.

For example K 1 0 passes and K 0 1 fails. A more surprising fact is that **two arbitrary failing words can never pass by applying one to the other**. Their internal atoms may erase arguments. The proof below also rules out an unbounded erasure search at the recursive head of [C006](../research/claims/C006.md).

## 1. Closure

Call an atom nonerasing if its body uses every formal argument. This includes every unary atom. A failed word means any word w for which E(w) is false, with no restriction on its internal syntax.

**Theorem.** Form a finite application tree over the following pieces.

* Any failed words.
* Arbitrary nonerasing proper atoms.
* The permitted variable 1.

The whole tree fails E exactly when there is a failed piece in this decomposition.

Some preliminaries follow directly from the four rules of E. Every atom passes, even an erasing atom. Supply the required number of permitted variables by the ready rule and contract. The resulting application tree over 1 passes by splitting. Thus every word with no 0 passes. If a word fails, a head step preserves failure by the head rule. For binary C, failure of C x forces failure of x, by splitting in the converse direction. It also forces C to use its first argument. Otherwise C x 1 steps to a tree over 1 and C x passes.

First prove that a head step of such a tree gives another tree of the same class and preserves presence of a failed piece whenever one was present. If the step is internal to one failed piece, it is a head step there too and the preceding paragraph applies. At a fork a head step in its left child follows by induction. This leaves two contractions at the root.

* At U x with unary U, that atom cannot be a failed piece. The result is a nonempty application tree of copies of x. Any failed piece persists.
* At (C x) y, consider the left child. If it is a fork in the decomposition, C must be a nonerasing atom. The result contains copies of both x and y. If the left child is a single piece, it can only be a failed word. Now x is itself a permissible failed piece and C uses its first argument. The result contains x, even if y is discarded.

Suppose an E proof exists for such a tree with a failed piece. Induct on proof height. A single failed leaf is impossible by definition. Variable 1 cannot contain a failed piece. At a fork, splitting requires a shorter proof for a child containing a failed piece. A head step leaves a tree with a failed piece by the preceding argument. The ready rule merely appends another permitted leaf, again leaving a shorter proof of the prohibited kind. This exhausts the proof rules. In the absence of failed pieces the tree contains no 0 and passes. This proves the theorem.

It follows that in any nonempty application tree built from arbitrary copies of a **single** word t and nonerasing atoms, with at least one copy of t, E holds exactly when E(t) holds. The positive direction follows by splitting and the atom tests. For the negative direction take each copy as a failed piece. For words containing only nonerasing atoms and variables, E is just literal absence of 0.

## 2. The apparently unbounded iteration

Let b be any application tree of x and y, allowing either to be absent. Put

    P x y = (x x) b[x,y],     R = P P,     F(t) = b[P,t].

For arbitrary marked t we have

    E(R t)    iff    E(Fⁿ(t)) for some n ≥ 0
              iff    E(t) or b omits y.

Here P is a single proper binary atom. For the first equivalence, R t is never ready. The only head step is the root contraction R t → R (F(t)), since P P is still unsaturated. After each update the outer form is again R applied to one argument, so it stays unready. Any finite proof must eventually split. The right child of the split is an iterate, and the closed left child R always passes. Conversely take the specified number of steps and split.

If b omits y, the first update is closed and passes. Otherwise P uses both arguments. R t and every Fⁿ(t) are then trees over the nonerasing P and at least one copy of t. Apply Section 1. This proves the second equivalence. With b = x the update erases immediately. With b = y or b = y y even infinitely many trials cannot help a failed input.

The same reasoning about the whole input works if the proper head is changed to P x y = (x x) b[x,y] x, as in [the synchronized construction](2026-12-13-sync.md). If b uses y, P is nonerasing. Otherwise a single head step yields a closed word. This argument covers E. It does not decide intersection of the original orbits modulo conversion.

## 3. The erasing boundary

Removing the nonerasing condition from the context theorem would allow K 1 0. Variable 0 fails, yet this application succeeds. There is also no single bottom-up tree automaton recognizing E on **all** words over the two atoms K,I and the mark 0.

For n ≥ 0 let T₀ = I, Tₙ₊₁ = K Tₙ. Supply m separate copies of 0 on the right, in left-associated applications. The result passes E exactly when m ≤ n. Indeed if m ≤ n, head steps give the closed word Tₙ₋ₘ. Otherwise they give 0 followed by m−n−1 more copies of 0. This fails by Section 1. The answer is unchanged by the steps in either direction by the marking theorem, since replacing 0 by 1 commutes with each step.

If a fixed finite deterministic table recognized E, two distinct Tᵢ,Tⱼ with i < j would have the same state. Appending j copies of 0 to both forces the same answer, a contradiction. A nondeterministic bottom-up table can be replaced by the deterministic table of sets of its possible states. This excludes a single recognizer of E, not a family of finite certificates chosen after the input. Even the K,I fragment belongs to a decidable equality family.

This answers the marked iteration question by reducing it to the test on the initial argument. The initial E test on arbitrary words remains open here. There is no reduction of the closed mixed question to this test alone.
