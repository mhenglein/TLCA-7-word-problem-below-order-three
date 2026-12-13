# A finite comparison with constant functions

13 December 2026 · ordinary proof · [A005](../research/approaches/A005.md)

**Proposed theorem.** Allow every unary atom a = λx.a[x], where a[x] is any nonempty application tree on x. Also allow K = λx y.x and every binary atom λx y.a[y]. Arbitrary closed application trees over this joint alphabet have decidable βη equality.

## 1. The syntax seen by reduction

Write C(t) for λz.t with t closed. Thus a binary atom ignoring its first argument is C(a). Work with raw expressions made of unary atoms, K, C and application. The rules, in every context, are

    a t → a[t]       K t → C(t)       C(t) u → t.

**Closed image lemma.** For any raw expression w, every finite sequence of forward β or η contractions from its translation lifts to a raw reduction of the same length from w, with a unique decoding at each vertex. All those vertices are η-normal.

**Proof.** This translation is injective up to bound names. At a lambda, a closed body identifies C. Otherwise an inner lambda identifies K, and a tree of the bound variable identifies the unary shape. Decode a translated application by decoding both children. Decode a lambda by the body test just given, recursively decoding the closed body in the C case. This is a left inverse by induction.

First, structural induction proves that every translation is closed and η-normal. Unary atoms have nonempty operator subtrees containing the bound variable, so they cannot η-contract. Neither binder of K has an application body. In C(t) the induction hypothesis gives a closed η-normal body, which cannot end in a free occurrence of the new variable. At application the only possible η redexes are in the children, excluded by induction.

To reflect a single forward step, induct on the raw expression. At atoms there is no step. At C(t) the only possibility is a step inside t. The induction hypothesis supplies its raw successor, still closed, so put C back. At an application, steps inside a child lift by induction. At its root the translated operator must be a lambda. The only possible source operators are a unary atom, K or C(t), and their capture-avoiding substitutions give precisely the three displayed rules. No η step is possible in any of these cases. Conversely each raw step translates to a β step.

Finally, induct on the number of steps. At length zero take w. At length m+1 apply the induction hypothesis to the first m steps, obtaining a raw endpoint v. The one-step result at v supplies the last raw contraction. Its target is a raw expression, so the first structural induction gives η-normality there, and injectivity gives uniqueness. This proves the lemma.

For arbitrary conversions, even with η expansions, use the common forward reduct given by Church-Rosser (Hindley and Seldin, 2008, Corollary 7.16.1). Both paths decode to the same raw endpoint up to bound names. Therefore βη equality on this image is exactly the raw congruence.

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

**Table bound.** Every H(a,j) is either an active level at most j or inert with all its symbols labelled b and indices at most j. At a leaf this is level j. A positive operator decrements. Operator b on a level i ≤ j produces a known level ≤ i or the single symbol X(b,i). Operator b on an inert argument copies only symbols in that argument, producing an inert result even for a leaf shape. Pairing with inert operator collects symbols from the two children and stays inert. This proves the bound by induction on a. The same cases with all inert expressions replaced by unknown agree with the four abstract fork instructions. At the fixed point an unresolved entry therefore has an inert right side H(b,j), with no larger indices. Every equation respects readback by the preceding known-entry proof and induction over the local evaluation. In particular it need not be oriented toward a smaller term.

For example, let p x = (x x) x. Then p p has the equation X(p,0) = [X(p,0),p]. At level one the shape gives (C(p) C(p)) C(p), reducing to p C(p) itself. Thus X(p,1) has a tautological equation. For M x = x x, the application M C(M) instead returns M. This distinguishes an exposed head from a cycle without treating different cycles as equal.

## 4. Evaluate the whole input

On values use the following operation s * t.

1. K returns C(t). A left C(v) returns v. An inert left value gives the pair [s,t].
2. For a unary a and an argument t = bⱼ use H(a,j) with the table for b, except when a = b. In that case use the table entry for j itself.
3. For a unary a and any other t, strip its outer C binders for classification only. Its base is either K or an inert value r. Evaluate a with all leaves t. In the K case every subtree gives Cⁱ(K) for some finite i. At zero left depth add one binder to the right result and otherwise decrement the left depth. In the inert case positive left depths decrement, and an inert left gives a pair. These are finite structural evaluations with no table calls.

Evaluate raw inputs bottom up, retaining C and using * for application. Readback of every result is convertible to its input, by the local rules and the table interpretation. In particular the exceptional table lookup is sound even at an unresolved index, by definition of the symbol.

Let ≈ be the congruence on values generated by all the ground equations under C and pairing. Equivalently use one-step rewrites of X to its right side in any value context, and their symmetric transitive reflexive closure. Each step replaces an inert value by an inert value.

**Stripping lemma.** If v ≈ w then their maximal outer C depths are equal. If v = C(s) and w = C(t) then s ≈ t. Removing all such binders leaves either the same bare atom or two inert bases.

**Proof.** For a single equation step, neither side of the equation has outer C, and both sides are inert by section 3. If a step changes a C-rooted value it is therefore strictly below that root and removing one C leaves exactly the same step in a smaller context. Repeat for all initial C constructors. At depth zero a bare atom admits no step in either direction, and an inert pair can change at its root only to another inert expression. A step strictly within a pair leaves its root in place. These arguments work in both directions. Induction on the length of the conversion gives identical depths at every vertex and allows the whole chain to be stripped one binder at a time, proving the lemma.

These facts imply * respects ≈. For step 1 use compatibility of the constructors and stripping. For step 2 the inputs are identical. In step 3 the K case has identical inputs. With an inert base use induction on the shape, since decrement strips one C and the other operation is pairing.

More explicitly, suppose t ≈ u, both towers over inert values. For each shape s the two evaluations on t and u yield equivalent towers over inert values of the same depth. This includes depth zero. At a leaf this is the hypothesis. At a fork apply induction to both children. If the left results have positive depth, strip the first C from both left results, preserving equivalence by projecting their conversion chain. The right results are dropped. At depth zero both left results are inert. Form a pair using the two child equivalences, lifting the first chain in the left position and then the second chain in the right. This closes the induction without unfolding any cyclic symbol. For a change in the operator itself an inert operator stays inert, hence pairs as above. A C operator stays a C with equivalent child, so dropping the argument gives equivalent children. Bare operators cannot change. Lifting through raw contexts follows by induction over application and C.

The equation a * t ≈ a evaluated with leaves t and operation * now follows. For towers over K or an inert base this is by construction. For bⱼ the local H evaluation uses precisely * at each fork, since the only possible zero-depth active operator is b, and b applied to a tower over itself uses its table. For a = b the result agrees with that table modulo the ground equation or by the known fixed point. The other two raw rules hold literally. Consequently equivalent raw inputs give congruent values, including in contexts. Conversely congruent values have convertible readbacks, proving both implications.

## 5. Why the final test is finite

Orient each ground equation from its symbol to its unique right side. This system is confluent even without termination. Two single contractions are identical or at disjoint leaves, so commute. For precision allow an identity step on each side, so identical contractions also complete a square. Induction along a path of length m past one step gives a strip of m squares, since the opposite edge of each square is still a single step or identity. A second induction on the other path gives a rectangle and a common successor. Thus joinability is transitive by joining the two forward paths out of the middle term. It is reflexive and symmetric and contains every ground step in context, so every congruent pair has a common forward reduct. Starting from the two evaluated values, keep only labels b occurring in their symbols and indices up to the largest occurring for each b. Further expansions stay in this finite signature of equations by the level bound. Thus omitted equations cannot change the answer.

Use ground congruence closure on the two values and these finitely many equations. Take all their subterms, identify each equation's sides, and repeatedly merge terms of the same outer constructor whose corresponding children have merged. Stop when the finite partition stabilizes. Merges are sound. For completeness, interpret terms in the resulting classes plus a fresh default. Each constructor on a tuple of classes gives the class of any listed instance with those child classes, or the default if none exists. Stability makes this well defined. Every listed term evaluates to its own class, yielding a separating model for unmerged roots. Equivalently use unrestricted tree contexts here, since all equation steps on well-formed values preserve well-formedness in both directions.

This argument uses no fuel bound on reduction. It leaves out binary rules with both arguments used, and even rules λx y.a[x] other than K. In particular a constructor returning C(a[t]) could wrap an unresolved result, invalidating the inert-root argument. No novelty claim is made. Compare the reported subclasses in [the source audit](../sources/bibliography.md).
