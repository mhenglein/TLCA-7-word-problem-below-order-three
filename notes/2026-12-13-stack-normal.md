# Deciding normalization under binders for one nonerasing binary atom

13 December 2026 · [A057](../research/approaches/A057.md) · ordinary mathematical proof

**Theorem.** Given a proper binary P x y = b[x,y] in which both variables occur and a finite closed application tree over P, one can decide whether its lambda translation has a βη normal form. If so one can compute the form. There are no bounds on the body or the input.

For example P x y = x (y x) has a weakly normal word S₁ = P P. Contracting once in lambda calculus gives λz.P (z P). A further step below the binder gives λz t.(z P) (t (z P)), a normal form. In contrast, if P x y = (x x) y, the same initial contraction gives λz.(P P) z. There can be no normal form in that case.

The proof has two parts. Decide weak normalization even in the presence of free variables. Then test the exposed binders. The key bound is asymmetric. When following calls on open arguments, the numbers of pending prefixes on the open parts may grow. The closed indices in these calls can take only finitely many values. This permits a termination test by comparing earlier calls with later ones.

## 1. Preliminaries

A weak step contracts a saturated P in any application context. It translates to two β contractions. Write Pⁱ t for i successive prefixes P, associated to the right. The closed stacks are Sᵢ = Pⁱ P. A weak normal form need not be a lambda normal form.

We use the [nonerasing normalization results](../sources/bibliography.md#nonerasing-reduction-and-normal-forms). Here is the closure argument in detail. Say a term is nonerasing when the body of every abstraction contains its bound variable free. Translated atoms and variables have this property, and application preserves it. For nonerasing M,N, capture-avoiding substitution M[x:=N] preserves the property. The variable and application cases follow directly by induction. Under a binder λv choose v fresh for N and distinct from x. The induction hypothesis applies to the body, and each free v in the old body is still present. By the same induction the free variables of M[x:=N] are those of M except x, together with those of N if x was free in M. In a nonerasing redex (λx.M) N that condition always holds. Consequently the contractum has exactly the free variables of the redex. In any enclosing context the free-variable sets are therefore unchanged up to the root and the enclosing binders stay nonvacuous. Induction gives closure under every finite β path. In particular weak steps on words preserve their full sets of free variables.

In this fragment an infinite β reduction rules out any β normal form, even one reached by a different choice of steps. Existence of a β normal form is equivalent to existence of a βη normal form. We may therefore reject from an infinite β path, or accept by constructing a β normal form. Normalize the latter by η alone. This terminates by size and preserves β normality, since the removed abstraction could not have been the operator of an application.

If x x occurs as a subtree of b, reject every closed input except P itself. Every application tree with at least two leaves has a subtree P P. One β step there produces λz.b[P,z], containing another P P. Repeating at that occurrence gives the required infinite path. P itself is already β normal.

Assume henceforth that b has **no subtree x x**. Equivalently every subtree of b with a fork contains at least one y.

## 2. Weak normalization on open words

In addition to P, allow variable leaves. Every weak normal form is exactly one of

    Cᵢ       meaning Sᵢ,
    Oᵢ(V)    meaning Pⁱ V, where V = z W₁ … Wₘ,

with z a variable, m ≥ 0 and all Wⱼ weak normal forms. This follows by inspecting the left spine. At a P head at most one argument is permitted. Strip such prefixes until the remaining word is P or has variable head. Write Oᵢ when recording only the index. By Section 1 the free variables after a product are exactly the union of the operand sets. In particular a fork above an open leaf stays open, even if its other operand is closed.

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

Use the following algorithm on **actual** weak normal forms L,R. Write rec for the record projection. The path starts empty. All failures propagate immediately.

    product(L,R,path):
        p := (rec(L),rec(R))
        if p is closed on both sides:
            return the actual stack from the table, or fail
        if L is the bare P or has variable head:
            return the application L R
        if p = (Oᵢ₊₁,Cⱼ), j > 0 and b contains y y:
            fail
        if q ≤ p for some q in path:
            fail
        write L = P M
        return body(b,M,R,path extended with p)

    body(tree,M,R,path):
        at x return M
        at y return R
        at a fork (s t):
            U := body(s,M,R,path)
            V := body(t,M,R,path)
            return product(U,V,path)

Only unfinished calls are on the path. Sibling calculations share their ancestors but do not inherit each other's completed calls. The input tree itself is evaluated bottom up with an empty path at each product. A variable name or a list of its arguments may be ignored in the stopping test, never when inspecting the returned word below binders.

This is sound. A successful computation for the original call would force a strictly smaller subproof for this later call. By Section 2.1 this gives a proof for the earlier call of smaller height than its own subproof. To rule out a nonminimal earlier subproof, start with a proof for the original call of least height **at every node**. This is possible by determinism of results and replacing each premise by a least-height proof, recursively. The contradiction follows. Equivalently, the least height strictly decreases on every required edge of a successful computation. A failure propagates since all constituent applications are needed.

If the computation did not stop there would be an infinite path, because each body is finite. Along a subsequence the two record kinds and every closed index are fixed by Section 2.2. At most two natural numbers remain free. In any infinite sequence of naturals either one value occurs infinitely often, or each finite initial segment occurs just finitely often and one can select a strictly increasing subsequence. Apply this argument to each free coordinate in turn. Two calls in their original order are now nondecreasing, contrary to the test. This proves termination and hence decides weak normalization on open words.

## 3. Testing the binders above a variable

We next decide the existence of a β normal form for Pⁱ z, with z an inert variable. Call this test B(i). A weak normal form Pⁱ V, where V = v W₁ … Wₘ has variable head, is β normalizable exactly when B(i) holds and each Wⱼ is β normalizable.

For necessity, any infinite β path in Wⱼ lifts one step at a time at its fixed position in Pⁱ V, with all surrounding applications unchanged. If a term has no β normal form it has such a path, by repeatedly choosing a redex. Also any infinite β path from Pⁱ z lifts after substituting V for a fresh z. Indeed rename binders in each step to avoid capture. Each redex still contracts to the substituted contractum by the substitution rule, including when several copies of V occur. Section 1 rules out both kinds of infinite path when Pⁱ V normalizes.

For sufficiency reduce Pⁱ z to a β normal form N. Substituting V for z throughout this path reaches N[z:=V]. Normalize each Wⱼ under the head v in each substituted copy. These occurrences are disjoint since they replaced distinct variable leaves. The resulting term is N with the same variable-headed normal form inserted at each free z. No new redex appears at a boundary, since the inserted head is a variable. This works even if the original V shares variable names with the surrounding term. Only the placeholder z and the local binders need to be fresh.

B(0) succeeds. For i > 0 take the first β step

    Pⁱ z → λw.b[Pⁱ⁻¹ z,w].

Use Section 2 on the body. Failure supplies an infinite path, since otherwise a weak normal form would be reached. On success take an actual weak normal form. It is an application tree made from w and Pʲ z for 0 ≤ j ≤ i−1. Indeed this grammar contains the initial body and is closed under weak steps. No piece is a bare P. A binary head firing across pieces can only consume the first P of a piece Pʲ z with j > 0. Its remaining argument Pʲ⁻¹ z is again available and the body just combines this with the other operand. No redex occurs inside an individual piece.

Consequently the new weak normal form is made of variable-headed applications and pieces Pʲ z with smaller j. An applied piece with j > 0 would be a redex, so such pieces appear only as whole arguments or a whole result. Use B(j) for these pieces and descend through the arguments at variable heads. This terminates by induction on i and finite tree traversal. Finite β reductions to a weak normal form do not affect the answer, by confluence or the nonerasing property.

### 3.1. In fact all B(i) succeed here

This shortcut uses the standing exclusion of x x. First Oₘ · O₀ always has a finite derivation with result O₀. Induct on m. The case m = 0 is immediate. At m > 0 use b[Oₘ₋₁,O₀]. Every fork in this body evaluates to O₀ by structural induction. If its left child is a fork or a y leaf the operator is O₀. If it is x the other child must be y or a fork, so the needed result follows from the induction hypothesis on m. This also shows that opening Pⁱ z always succeeds weakly. Section 3 then gives B(i) by induction on i, since all the remaining pieces have shorter prefixes.

For b = xᵏ y the product Cₘ · Oⱼ(V) returns Oⱼ₊ₖᵐ(V), keeping the same V. Indeed a bare P adds one prefix. Each successive m gives k iterations of the preceding operation, which proves the formula. Thus opening Sᵢ for i > 0 gives a body reducing to P raised to kⁱ prefixes on z, with no other arguments. All these stacks normalize. The formulas allow a decision without expanding even this intermediate word.

## 4. Testing closed stacks

First weakly normalize the given closed input by the closed table. If that fails reject by Section 1. For a resulting Sᵢ, P itself at i = 0 is β normal. For i > 0 start with

    Sᵢ → λz.b[Sᵢ₋₁,z].

Use Section 2 on the body. Failure rejects. On success take a weak normal form and decompose it by the grammar of Section 2. At each open component use Section 3 and continue through the actual arguments of its variable head. At each closed component Sⱼ stop the traversal there. If j < i, test the closed stack recursively. If j ≥ i, reject. In fact Sⱼ contains a literal Sᵢ, so the displayed nonempty β reduction sequence has returned an occurrence of its own starting term. Repeating at that occurrence gives an infinite β path. The component is closed even beneath the new binder.

More explicitly the closed test and the traversal call one another. A closed test at i > 0 starts a traversal with bound i at the resulting weak normal form. At an open record Oⱼ(V) take the conjunction of B(j) with the traversals at the actual arguments of V, all with the same bound. At Cⱼ return false if j ≥ i, otherwise return the closed test at j. These are finite tree traversals, all calls of B terminate and the other recursive closed tests reduce i. This proves the theorem.

For the decision alone one can compress this traversal. Store the root record of a weak normal form and the set of all records visited **after** that root by the traversal, stopping at closed components. A closed stack has empty extra set. Prefixing or removing a prefix changes only the root index. When an O₀ operator receives an argument its extra set gains the argument's root and the entire extra set of the argument. These rules are exact by the grammar in Section 2. They commute with each product calculation by induction on its derivation. The stopping comparison still uses only the root records. At a fixed bound all obligations combine by conjunction, so duplicate records need only be tested once. This is a projection for deciding normalization. To reconstruct a normal form one may instead run any β normalization strategy on the original term after a positive decision, then normalize by η.

### 4.1. A right comb where the second prefix fails

Avoiding x x is insufficient, even for right combs. Take P x y = x (x (y y)). For a variable z, put D = z z. Opening S₁ gives λz.P (P D). This normalizes. In fact P D applied to any normalizing U reduces to D (D (U U)), which normalizes **when U U does**. To check P (P D), open to λt.(P D) ((P D) (t t)). Here the inner application on t t reduces to a term with variable head z and normal arguments. Its self-application is again normalizable, so the outer application also normalizes.

Now S₂ opens to λz.S₁ (S₁ D). Weakly, S₁ D reduces to T = P (P (D D)). The outer S₁ T reduces to P (P (T T)). With M = P (D D) we have T T → M (M (T T)), and can repeat inside. Thus S₂ has no βη normal form. The infinite path is entirely below a binder after the opening step.

## 5. What equality tests follow

The input atoms may be given separately for the two words. If both sides have normal forms, compute and compare them up to bound names by Church-Rosser. If just one does, the pair is unequal. When neither has a normal form this method returns no conclusion. In particular, the [last example of the weak table](2026-12-13-stack-domain.md#4-connection-with-the-lambda-question) still gives an equality.

The bound used one nonerasing binary atom per input. Even the order on open prefixes would need a new argument with multiple possible letters. Nonerasure also matters in the strict evaluation of a body and in the use of an infinite β path. These limits leave the [mixed question](../research/problem.md) open.
