# A finite comparison with constant functions

13 December 2026 · proof candidate · [A005](../research/approaches/A005.md)

**Proposed theorem.** Allow every unary atom a = λx.a[x], where a[x] is any nonempty application tree on x. Also allow K = λx y.x and every binary atom λx y.a[y]. Arbitrary closed application trees over this joint alphabet have decidable βη equality.

## 1. The syntax seen by reduction

Write C(t) for λz.t with t closed. Thus a binary atom ignoring its first argument is C(a). Work with raw expressions made of unary atoms, K, C and application. The rules, in every context, are

    a t → a[t]       K t → C(t)       C(t) u → t.

This translation is injective up to bound names. At a lambda, a closed body identifies C. Otherwise an inner lambda identifies K, and a tree of the bound variable identifies the unary shape. A C binder cannot be an η redex since its body is closed. The other atoms admit no internal βη steps. Every forward step therefore stays in this grammar and is one of the displayed rules. By untyped βη Church-Rosser, equality of translations is exactly the congruence of these equations. In particular a weak treatment that leaves K t opaque would be inadequate.

## 2. A finite table with a symbolic value for a cycle

Use values built from unary atoms, K, C(v), and inert expressions. Inert expressions are symbols X(b,j), to be specified below, or pairs [s,t] whose left child s is inert and whose right child t is any value. Read pairs as applications. Write bⱼ = Cʲ(b) for a unary b and j ≥ 0.

Fix b and a bound n. In a tree whose leaves all equal bⱼ for one j ≤ n, the only possible active results are bᵢ with 0 ≤ i ≤ j. Indeed, applying bᵢ with i > 0 returns bᵢ₋₁ regardless of the argument. The case that needs a table is b applied to bᵢ. Applied to an inert argument, b simply makes its shape of copies, with every fork an inert pair.

For clarity the following construction proves the active-result bound without presupposing termination. Take a table T with entries Tᵢ either unknown or a level k ≤ i. Evaluate a shape a at level j with this table. Each leaf is j. At a fork with results l,r return

- unknown if l is unknown,
- l−1 if l > 0,
- unknown if l = 0 and r is unknown,
- Tᵣ otherwise.

Use bottom-up finite evaluation, including both children, even when a result is discarded. Each known answer is ≤ j by induction. Start with all unknown and simultaneously replace Tⱼ by the evaluation of shape b at j. This map is monotone for unknown below the incomparable known levels, by inspection of each case. Hence at most n+1 strict rounds occur. The table at smaller indices is independent of the bound since no evaluation starting at j looks above j.

Read every known entry Tⱼ = k as the convertible equation b bⱼ = bₖ. Proof by induction on the round. A known result of a shape at j reads back to a term convertible to its indicated level. At a positive left level use erasure without requiring a known right result. At left level zero with both results known use the preceding table. Apply this reasoning to b[bⱼ], the contractum of b bⱼ. No converse about unknown entries is required.

## 3. Keep the unresolved equations

At the fixed table replace each remaining unknown Tⱼ by a distinct inert symbol X(b,j), read back as b bⱼ. A known level k stands for bₖ. Define H(a,j) by evaluating the shape a with leaves bⱼ. A positive left level still decrements, and b on a level uses the table. With inert left result s and right result t return [s,t]. With b on inert t, return its shape b[t] made of pairs, including just t for the identity.

By induction, replacing inert results by unknown gives exactly the fixed-table evaluation of a. Hence H(b,j) is inert precisely for unresolved j. In those cases impose the ground equation

    X(b,j) = H(b,j).

All symbols on the right have the same b and indices at most j. Every equation respects readback by the preceding known-entry proof and induction over the local evaluation. In particular it need not be oriented toward a smaller term.

For example, let p x = (x x) x. Then p p has the equation X(p,0) = [X(p,0),p]. At level one the shape gives (C(p) C(p)) C(p), reducing to p C(p) itself. Thus X(p,1) has a tautological equation. For M x = x x, the application M C(M) instead returns M. This distinguishes an exposed head from a cycle without treating different cycles as equal.

## 4. Evaluate the whole input

On values use the following operation s * t.

1. K returns C(t). A left C(v) returns v. An inert left value gives the pair [s,t].
2. For a unary a and an argument t = bⱼ use H(a,j) with the table for b, except when a = b. In that case use the table entry for j itself.
3. For a unary a and any other t, strip its outer C binders for classification only. Its base is either K or an inert value r. Evaluate a with all leaves t. In the K case every subtree gives Cⁱ(K) for some finite i. At zero left depth add one binder to the right result and otherwise decrement the left depth. In the inert case positive left depths decrement, and an inert left gives a pair. These are finite structural evaluations with no table calls.

Evaluate raw inputs bottom up, retaining C and using * for application. Readback of every result is convertible to its input, by the local rules and the table interpretation. In particular the exceptional table lookup is sound even at an unresolved index, by definition of the symbol.

Let ≈ be the congruence on values generated by all the ground equations under C and pairing. Equivalently use one-step rewrites of X to its right side in any value context, and their symmetric transitive reflexive closure. Each step replaces an inert value by an inert value. Neither a tower over K nor a tower over a unary atom can change. The depth of outer C binders over an inert base is invariant. A chain between C-values strips to a chain between their children. These facts imply * respects ≈. For step 1 use compatibility of the constructors and stripping. For step 2 the inputs are identical. In step 3 the K case has identical inputs. With an inert base use induction on the shape, since decrement strips one C and the other operation is pairing.

The equation a * t ≈ a evaluated with leaves t and operation * now follows. For towers over K or an inert base this is by construction. For bⱼ the local H evaluation uses precisely * at each fork, since the only possible zero-depth active operator is b, and b applied to a tower over itself uses its table. For a = b the result agrees with that table modulo the ground equation or by the known fixed point. The other two raw rules hold literally. Consequently equivalent raw inputs give congruent values, including in contexts. Conversely congruent values have convertible readbacks, proving both implications.

## 5. Why the final test is finite

Orient each ground equation from its symbol to its unique right side. This system is confluent even without termination. Two single contractions are identical or at disjoint leaves, so commute. Pasting squares gives confluence and hence a common forward reduct for any congruent pair. Starting from the two evaluated values, keep only labels b occurring in their symbols and indices up to the largest occurring for each b. Further expansions stay in this finite signature of equations by the level bound. Thus omitted equations cannot change the answer.

Use ground congruence closure on the two values and these finitely many equations. Take all their subterms, identify each equation's sides, and repeatedly merge terms of the same outer constructor whose corresponding children have merged. Stop when the finite partition stabilizes. Merges are sound. For completeness, interpret terms in the resulting classes plus a fresh default. Each constructor on a tuple of classes gives the class of any listed instance with those child classes, or the default if none exists. Stability makes this well defined. Every listed term evaluates to its own class, yielding a separating model for unmerged roots. Equivalently use unrestricted tree contexts here, since all equation steps on well-formed values preserve well-formedness in both directions.

This argument uses no fuel bound on reduction. It leaves out binary rules with both arguments used, and even rules λx y.a[x] other than K. In particular a constructor returning C(a[t]) could wrap an unresolved result, invalidating the inert-root argument. No novelty claim is made. Compare the reported subclasses in [the source audit](../sources/bibliography.md).
