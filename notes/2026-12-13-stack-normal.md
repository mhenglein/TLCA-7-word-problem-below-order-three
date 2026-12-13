# Deciding normalization under binders for one nonerasing binary atom

13 December 2026 · [A057](../research/approaches/A057.md) · ordinary mathematical proof

**Theorem.** Given a proper binary P x y = b[x,y] in which both variables occur and a finite closed application tree over P, one can decide whether its lambda translation has a βη normal form. If so one can compute the form. There are no bounds on the body or the input.

For example P x y = x (y x) has a weakly normal word S₁ = P P. Contracting once in lambda calculus gives λz.P (z P). A further step below the binder gives λz t.(z P) (t (z P)), a normal form. In contrast, if P x y = (x x) y, the same initial contraction gives λz.(P P) z. There can be no normal form in that case.

The proof has two parts. Decide weak normalization even in the presence of free variables. Then test the exposed binders. The key bound is asymmetric. When following calls on open arguments, the numbers of pending prefixes on the open parts may grow. The closed indices in these calls can take only finitely many values. This permits a termination test by comparing earlier calls with later ones.

## 1. Preliminaries

A weak step contracts a saturated P in any application context. It translates to two β contractions. Write Pⁱ t for i successive prefixes P, associated to the right. The closed stacks are Sᵢ = Pⁱ P. A weak normal form need not be a lambda normal form.

We use the [nonerasing normalization results](../sources/bibliography.md#nonerasing-reduction-and-normal-forms). A term built by application from P and variables has no vacuous abstraction. The same holds in all its β reducts. Each β contraction uses its argument at least once, so it cannot remove the last occurrence witnessing use of a surrounding binder. In this fragment an infinite β reduction rules out any β normal form, even one reached by a different choice of steps. Existence of a β normal form is equivalent to existence of a βη normal form. We may therefore reject from an infinite β path, or accept by constructing a β normal form. Normalize the latter by η alone. This terminates by size and preserves β normality, since the removed abstraction could not have been the operator of an application.

If x x occurs as a subtree of b, reject every closed input except P itself. Every application tree with at least two leaves has a subtree P P. One β step there produces λz.b[P,z], containing another P P. Repeating at that occurrence gives the required infinite path. P itself is already β normal.

Assume henceforth that b has **no subtree x x**. Equivalently every subtree of b with a fork contains at least one y.

## 2. Weak normalization on open words

In addition to P, allow variable leaves. Every weak normal form is exactly one of

    Cᵢ       meaning Sᵢ,
    Oᵢ(V)    meaning Pⁱ V, where V = z W₁ … Wₘ,

with z a variable, m ≥ 0 and all Wⱼ weak normal forms. This follows by inspecting the left spine. At a P head at most one argument is permitted. Strip such prefixes until the remaining word is P or has variable head. Write Oᵢ when recording only the index. A word with a variable cannot reduce to a closed word, since weak reductions preserve the set of free variables.

A product of two records is defined by finite evaluation. On a bare P and an inert head the answers are

    C₀ · Cⱼ = Cⱼ₊₁,      C₀ · Oⱼ = Oⱼ₊₁,      O₀ · t = O₀.

For X equal to C or O, use the following rule for all i ≥ 0.

    Xᵢ₊₁ · t = evaluation of b[Xᵢ,t].

Here each application in b must be evaluated on the two records of its children, from the leaves up. We keep a product only if there is a finite computation by the rules. Both children are required, so an undefined child makes the whole word undefined. A variable starts with record O₀. The closed products Cᵢ · Cⱼ use the [complete table](2026-12-13-stack-domain.md) and need no further recursive calls.

The rules are exact. Finite evaluations are deterministic by induction on their proofs. A successful product on actual weak normal forms is realized by a weak reduction to the indicated kind of weak normal form. For the third base case append the right word to the variable's list. For a positive prefix count take one saturated step, then use the smaller product derivations at each fork of b. These operations can also return the actual word. Conversely partial evaluation is invariant under each weak step, including undefinedness, just as for closed stacks. If either actual argument of a saturated head is undefined, its occurrence in b makes the result undefined. When both are defined, the product rule is exactly the evaluation of the contractum. Invariance lifts to every application context. Every weak normal form evaluates to its own record. This proves the characterization, and shows that a defined product has label O if and only if an operand does.

### 2.1. A monotonicity property

Keep all C indices fixed. Order O records by their indices, so Oᵢ ≤ Oⱼ for i ≤ j. Records of different kinds are incomparable. Order a pair componentwise.

If a product is defined then every smaller pair has a defined product with no larger result and no greater proof height. Use one node per product, with the product invocations at forks of b as its direct children, including the invocation at the root fork. Base products and successful closed table lookups have height zero.

Induct on a successful derivation. The base cases preserve the assertion. A positive open operator Oᵢ₊₁ shortened to O₀ gives the least possible open result at once. Otherwise the rule on the two smaller inputs uses the same b and passes smaller records to its leaves. In evaluating b from the leaves up, the two new arguments at each fork are smaller by the conclusions already obtained for its children. Apply the inductive hypothesis on the original product invocation at this fork. This preserves the height bound and finishes the induction. No monotonicity in a closed index is being asserted.

### 2.2. Finitely many closed indices on a path

Start one product with at least one open operand. Each recursive call with an open operand has at most one closed index. Closed-only products are handled directly and do not continue the path. A pair of open operands can never create a closed result or a closed argument in its body.

For an invocation Cᵢ₊₁ · Oⱼ, the only possible closed records in its body are copies of Cᵢ at x leaves. Indeed every fork contains y. For Oᵢ₊₁ · Cⱼ there are two possibilities.

* If b has no subtree y y, no fork contains only y. Thus its only closed records are the copies of Cⱼ.
* If b has a subtree y y, then Cⱼ · Cⱼ is undefined for every j > 0. A finite derivation by the original closed rules would have to include that same product at the y y fork in its own body, with strictly smaller height. Consequently Oᵢ₊₁ · Cⱼ for j > 0 is also undefined. Reject it **before** starting the recursion. For j = 0 the only closed records come from subtrees on y alone, evaluated at C₀. There are only finitely many of those subtrees. Their defined values can be computed once from the closed table.

Thus a bound is the maximum of zero, the starting closed index if present and the indices of these last finitely many defined values. It is a bound on the current product computation. To evaluate a whole input start a separate such computation at each fork after computing its operands.

### 2.3. The stopping test

Use the strict rules depth first, evaluating every needed fork of b from its two children. Handle base cases, closed lookups and the immediate failure above directly. Keep earlier unfinished product calls on a path. If any earlier such pair is ≤ the current one, reject.

This is sound. A successful computation for the original call would force a strictly smaller subproof for this later call. By Section 2.1 this gives a proof for the earlier call of smaller height than its own subproof. To rule out a nonminimal earlier subproof, start with a proof for the original call of least height **at every node**. This is possible by determinism of results and replacing each premise by a least-height proof, recursively. The contradiction follows. Equivalently, the least height strictly decreases on every required edge of a successful computation. A failure propagates since all constituent applications are needed.

If the computation did not stop there would be an infinite path, because each body is finite. Along a subsequence the two record kinds and every closed index are fixed by Section 2.2. At most two natural numbers remain free. In any infinite sequence of naturals either one value occurs infinitely often, or each finite initial segment occurs just finitely often and one can select a strictly increasing subsequence. Apply this argument to each free coordinate in turn. Two calls in their original order are now nondecreasing, contrary to the test. This proves termination and hence decides weak normalization on open words.

## 3. Testing the binders above a variable

We next decide the existence of a β normal form for Pⁱ z, with z an inert variable. Call this test B(i). A weak normal form Pⁱ V, where V = v W₁ … Wₘ has variable head, is β normalizable exactly when B(i) holds and each Wⱼ is β normalizable.

For necessity, each Wⱼ is a subterm. An infinite reduction of Pⁱ z would also lift after substituting V for a fresh z. Each β step remains a β step under capture-avoiding substitution. Either type of infinite path precludes normalization by Section 1. For sufficiency take a β normal form of Pⁱ z and substitute the variable-headed normal form of V for z. This is reachable by the corresponding substitutions and reductions of the copies of V. No new redex appears, because the inserted term has variable head. This works even when names elsewhere coincide, choosing z and the local binders fresh.

B(0) succeeds. For i > 0 take the first β step

    Pⁱ z → λw.b[Pⁱ⁻¹ z,w].

Use Section 2 on the body. Failure supplies an infinite path, since otherwise a weak normal form would be reached. On success take an actual weak normal form. It is an application tree made from w and Pʲ z for 0 ≤ j ≤ i−1. Indeed this grammar contains the initial body and is closed under weak steps. No piece is a bare P. A binary head firing across pieces can only consume the first P of a piece Pʲ z with j > 0. Its remaining argument Pʲ⁻¹ z is again available and the body just combines this with the other operand. No redex occurs inside an individual piece.

Consequently the new weak normal form is made of variable-headed applications and pieces Pʲ z with smaller j. An applied piece with j > 0 would be a redex, so such pieces appear only as whole arguments or a whole result. Use B(j) for these pieces and descend through the arguments at variable heads. This terminates by induction on i and finite tree traversal. Finite β reductions to a weak normal form do not affect the answer, by confluence or the nonerasing property.

## 4. Testing closed stacks

First weakly normalize the given closed input by the closed table. If that fails reject by Section 1. For a resulting Sᵢ, P itself at i = 0 is β normal. For i > 0 start with

    Sᵢ → λz.b[Sᵢ₋₁,z].

Use Section 2 on the body. Failure rejects. On success take a weak normal form and decompose it by the grammar of Section 2. At each open component use Section 3 and continue through the actual arguments of its variable head. At each closed component Sⱼ stop the traversal there. If j < i, test the closed stack recursively. If j ≥ i, reject. In fact Sⱼ contains a literal Sᵢ, so the displayed nonempty β reduction sequence has returned an occurrence of its own starting term. Repeating at that occurrence gives an infinite β path. The component is closed even beneath the new binder.

Traversal is finite, all calls of B terminate and the only other recursive calls reduce i. This proves the theorem.

## 5. What equality tests follow

The input atoms may be given separately for the two words. If both sides have normal forms, compute and compare them up to bound names by Church-Rosser. If just one does, the pair is unequal. When neither has a normal form this method returns no conclusion. In particular, the [last example of the weak table](2026-12-13-stack-domain.md#4-connection-with-the-lambda-question) still gives an equality.

The bound used one nonerasing binary atom per input. Even the order on open prefixes would need a new argument with multiple possible letters. Nonerasure also matters in the strict evaluation of a body and in the use of an infinite β path. These limits leave the [mixed question](../research/problem.md) open.
