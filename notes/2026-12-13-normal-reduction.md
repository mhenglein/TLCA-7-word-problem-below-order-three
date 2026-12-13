# Mixed nonerasing normalization reduces to closed stack products

13 December 2026 · [A058](../research/approaches/A058.md) · ordinary mathematical proof

Use **all** proper unary and binary atoms that use every argument. Mix them freely. A stack is a finite word of zero or more bare binary prefixes followed by one bare atom, associated to the right. Its terminal atom can have either arity. A weak step contracts a saturated head in any application context. By [C002](../research/claims/C002.md) the stacks are exactly the closed weak normal forms.

**Theorem.** A decision algorithm for the following question suffices to decide whether any closed mixed input in this grammar has a βη normal form.

> Given two stacks S,T, does the application S T have a weak normal form?

The test need only answer yes or no. In particular there is no oracle for open words or binder bodies. This is a reduction. We do not assume a procedure for the displayed question has been found.

The nonerasing hypothesis is essential. Put K x y = x, I x = x and D x = x x. The unrestricted word (K I) (D D) has normal form I, although strict evaluation of D D fails. The algorithm below excludes K.

For instance, even when S,T have just one terminal P, the test need not be a test of whether their product normalizes as a lambda term. For P x y = (x x) y, P P is a stack but has no βη normal form. The distinction is essential to the argument.

## 1. Start with actual weak normal forms

Every β contraction of a translated input is nonerasing, including those below binders. As in [the single-atom argument](2026-12-13-stack-normal.md#1-preliminaries), a single infinite β path rules out a βη normal form by the [nonerasing normalization theorem and βη normal form equivalence](../sources/bibliography.md#nonerasing-reduction-and-normal-forms). Conversely a constructed β normal form can be normalized further by η. We will use these facts on open words too. Weak steps translate into nonempty β paths.

Normalize the original word from the leaves up. At each fork the two computed stacks meet the oracle's exact input condition. On yes, enumerate weak reductions until finding an actual weak normal form. On no, the product has an infinite weak path, since a finite maximal path would end at a normal form. It is a subterm of an actual reduct, so we may reject the original lambda input. Otherwise we obtain one closed stack S and only have to test S.

A bare atom is β normal. A nontrivial stack B t with B x y = b[x,y] opens by one β step to

    λz.b[t,z].

We need to process this open body, an application tree on just t and z. In particular, the two subtrees of the original closed input may have had completely unrelated terminals. After it reduces to S only that stack's terminal matters for further calls.

## 2. Which letters can be prefixed?

Fix a stack s with terminal a. A suffix includes the whole stack and every stack obtained by removing some leading binary letters. Let L be all application trees with leaves that are suffixes of s or single variables. A leaf may thus stand for a whole stack. Every weak reduct of an L word is again in L.

Indeed no step takes place inside a suffix. At a unary contraction its argument is available as a tree. At a binary redex (B X) Y both arguments are available unless B X was a single suffix. In that case X is a shorter suffix. Rebuilding an arbitrary body on these arguments remains in L. This also proves closure in contexts.

In such a tree the only possible bare atom is a. In particular at any point where the left child of a fork of this decomposition is a bare binary, it is a itself. By peeling prefixes, every **closed** weak normal form in L is a suffix of s preceded by zero or more copies of a. These copies are allowed only when a is binary. Write aⁿ r for n such copies above r. For unary a use only n = 0.

**Canonical records lemma.** The representation aⁿ r of a closed normal form is unique if r is chosen by stripping a leading a whenever the stack has at least two letters and its first letter is a. The process stops at the bare terminal or a suffix starting with a different atom. It must reach an original suffix, since the preceding argument supplied at least one representation and further stripping only shortens that suffix. The number removed and remaining suffix are now determined by the literal word. With unary a there are no removals.

An **open** weak normal form in L has a unique decomposition of the form

    aⁱ V,       V = v W₁ … Wₘ,

where v is a variable, the Wⱼ are weak normal forms in L and m ≥ 0. Again i is zero for unary a. A suffix is closed, so every prefix over an open expression must have been constructed by an actual fork in the decomposition. For a variable head, so must every application on its spine. Removing leading prefixes until the head is a variable determines i uniquely, and then the left spine determines v and its ordered argument list uniquely. For later recursive closed calls one may keep the same original s. Removing any prefix from aⁿ r again gives such a stack. These observations also hold for a single free variable.

## 3. An exclusion when a duplicates its first argument in a pair

Suppose a is binary with body h[x,y] containing a literal subtree x x. Then **a t is not β normalizable for any stack t ending in a**. Here t can itself contain many different letters.

Consider the closed part of L generated by suffixes of t. Every available operand at a redex contains at least one occurrence of the atom a, by the boundary argument of Section 2. The number of occurrences of a never decreases on a weak step. A head other than a preserves all operands at least once. A step on a removes one copy of a but duplicates the first argument, which contains a. This count uses single atom labels in the word syntax.

Let n ≥ 1 be the number of a in t. Start with a t and take one β step. The result contains the closed subterm t t under a binder. If t t has no weak normal form then we have an infinite β path. Otherwise reduce that occurrence to a stack. Its count of a is at least 2n. As a suffix of t has at most n such letters, the resulting stack has the form a t′ with at least one added prefix. Its tail t′ has at least 2n−1 ≥ n copies of a and terminal a. Repeat on the new occurrence of a t′ with t′ as the new base. This constructs an infinite β path in all cases. It also proves the assertion without any assumption on the decidability of normalization.

We will therefore stop with a negative normalization answer if such a stack occurs as an actual subterm. This is a lambda divergence test. It does **not** assert absence of a weak normal form of that subterm.

## 4. Weak calculation inside a binder

For an actual open body b[t,z] in Section 1 we give a procedure that either finds a weak normal form or proves there is no lambda normal form. The closed calculations in Section 3 explain why the latter answer can be appropriate even on a weakly normalizing word.

### 4.1. Records and calls

Keep a closed record C(r) for each actual closed stack r and an open record Oᵢ for aⁱ V. On successful evaluation retain the actual weak normal form as well. A variable starts at O₀. Use the following strict product computation. Evaluate both operands before using their product.

* On two closed stacks use the given oracle and the search of Section 1.
* A bare binary a in operator position prefixes the open operand, increasing its index by one. A bare unary a on an open operand can occur only when the terminal is unary, so the operand has index zero. Its unary shape on copies of a variable-headed value has variable head, hence index zero.
* O₀ accepts any argument by appending it to the variable head's list, giving O₀.
* For a closed nontrivial left stack B r on an open argument U, evaluate b[r,U] where b is the body of B. For a positive open operator aⁱ⁺¹ V on any argument U, evaluate h[aⁱ V,U] where h is the body of a.

Evaluation of a body means evaluating its forks from the leaves. A finite computation of a product consists of the calls at all these forks, each with its own computation. A direct base case or successful closed lookup has height zero. Any other successful product has height one plus the maximum of its child heights. A closed result can arise only when both operands were closed, since every weak step preserves the set of free variables. The cases above use only the records to determine the calculation, independent of the lists at variable heads.

**Independence of a variable head's arguments.** Fix a single binder calculation and its terminal a. Records from different such calculations are never compared. For the rules above before adding early exits, erase the variable head and its list from each open record. Retain closed stacks literally. For any two pairs of actual weak normal forms with identical projected records, each finite product derivation on one pair has a matching one on the other with the same projected answer, the same ordered tree of projected calls and the same height.

Induct on the given derivation. Closed lookups are identical. Prefixing by a bare binary changes only the open index. The O₀ rule appends to a list but returns O₀ in either case. With a unary terminal the argument has variable head. Every tree of its copies has variable head and is weakly normal, by induction on the unary body, even when a copied list contains closed terms. These give all the height-zero cases. In the remaining cases the same binary body is selected. Removing a prefix preserves equality of the projected operands. Traverse that body from the leaves up. At every fork the two input records agree, by the results at its children. Its product derivation is a proper premise of the given derivation. Apply the induction hypothesis there, retaining both height and projected output. This matches every child call and gives the same height at the root. Interchanging the two pairs proves the converse, including equality of least heights. Results on actual arguments are reconstructed while following the calls. No equality of the actual argument lists is implied.

Before adding early exits, finite success is equivalent to having a weak normal form. A finite computation is realized on actual words by the indicated weak steps and reductions of the body forks. In the other direction, partial evaluation, including undefinedness, is invariant under weak steps. To see this, one can first use the same rules on unrestricted open words, with an actual list of binary prefixes on an open record instead of the count, allowing arbitrary bare unary heads to evaluate their unary body on an operand. This interpretation includes the individual atoms of a suffix. A redex has the same value as its contractum by the corresponding body rule. If an operand is undefined the body also fails because it uses that operand. On closed products the oracle's success agrees with finite strict evaluation. One way to verify this last statement is to define the unrestricted rules first without an oracle. A binary leaf prefixes an argument. A unary leaf uses its unary body. A partial consumes its prefix by its binary body. The same invariance proof applies to these finite rules, all weak normal forms evaluate to themselves and finite evaluations give actual reductions. Thus the closed lookup is exact. Restrict to L with its suffixes as already evaluated leaves. Section 2 gives precisely the record types above. This proof uses no termination assumption on the unrestricted finite rules.

### 4.2. The stopping comparison

Order the open indices by ≤. Compare closed records only by literal equality of the stack. Give different kinds no comparison and compare pairs componentwise. For a pair with at least one open operand, if a computation succeeds, so does one on any smaller pair of the same kinds with the same closed operands. Its open result is no greater and its height is no larger.

This follows by induction on a successful computation, as in [the one-letter test](2026-12-13-stack-normal.md#21-a-monotonicity-property). Prefixing by a bare a is monotone. O₀ gives the least open result. If a positive open operator becomes O₀, use that rule immediately. Otherwise both applications use the same atom body on ordered arguments, since stripping a prefix from two positive open counts preserves order. During evaluation of that body apply the induction hypothesis at each fork. Closed-only subproducts have identical inputs and answers. No comparison of the values stored behind two variable heads is needed.

Now evaluate depth first. Reject if a current pair is greater than or equal to any earlier unfinished pair on its active call path. A finite success would give strictly decreasing **least** proof heights down this path, impossible by the preceding property. Indeed successful outcomes and the induced child queries are deterministic, so minimum heights can be used at every node. This test proves absence of a weak normal form, hence an infinite β path, for that required computation.

We also apply Section 3 when its dangerous closed stack actually occurs. This includes stacks obtained during evaluation of the selected body, since the evaluation up to any such point gives a real reduction in context. No rejection is made from a hypothetical lookup for a branch that is never executed.

### 4.3. The closed records are bounded

It remains to prove that along the unfinished path only finitely many closed records need to be distinguished. Fix s from Section 2. The closed-only lookups terminate and need no recursive path. Consider the calls in a product with at least one open argument.

If a is unary, every closed record is a suffix of s. If a is binary and h contains x x, any surviving closed record is again an original suffix. In fact every newly added prefix a gives a stack excluded by Section 3.

Suppose a is binary and h has no subtree x x. In a body calculation a closed subexpression can only come from a subtree using just the closed operand.

1. In a product C(B r) · Oᵢ with B different from a, the stack B r is an original suffix. Every closed subtree of its body is a fixed tree on the fixed shorter suffix r. Only finitely many such trees exist over all these cases.
2. In C(a r) · Oᵢ the only closed subtrees of the body are single copies of r. Every larger tree on the first variable alone would contain x x. Thus only prefix removal is needed.
3. In Oᵢ₊₁ · C(r) the only possible closed subtrees are trees on the second variable alone. If h contains no y y, these are just r. If h contains y y and r = a u, the body contains r r. Its step r r → h[u,r] again contains r r. Reject immediately for an infinite β path. Otherwise r is a fixed suffix of s, possibly the bare a. There are only finitely many pure subtrees to consider at these fixed suffixes.
4. Two open arguments cannot generate any closed record at a body fork.

For the finite lists of fixed closed trees, include all their subtrees and all defined closed stack results, using Section 1 for each tree. Include the original suffixes and close the resulting finite set under taking suffixes. This bounds every closed argument required along open paths, by induction on the calls. The finite list is a bound only. A failing precomputation on it never by itself rejects the input.

Here is the precise treatment of stored arguments. They never become operands of a further product on this path. A variable head cannot contract, and prefix removal above it exposes at most the whole variable-headed value. Prefixing preserves the list. A unary body on this value just copies whole lists, and appending an argument stores that argument unchanged. To bound the closed components that may later be visited, include all maximal closed stacks inside the starting lists and their suffixes. When a closed operand is appended to a list, it has already been produced as an active operand. When an open operand is appended, every closed component in it was already stored. By induction on completed calls, every stored closed component thus belongs to the enlarged finite set. A lookup producing a closed result does not have to expose its intermediate reducts as records. In the later binder traversal every stored component is an actual subterm in L by Section 2. Each new product computation gets its own local bound. No global bound independent of the starting stack is required.

There is therefore no infinite evaluation with these tests. An infinite path would have a subsequence with identical record kinds and identical closed operands. Among the remaining one or two natural number coordinates there are two pairs in nondecreasing order. In one coordinate either some number repeats infinitely often or there is an infinite strictly increasing subsequence. Pass to such a subsequence in each coordinate in turn. This contradicts Section 4.2. An infinite finitely branching computation would have an infinite path, which proves termination.

## 5. Completing the binder tests

For any finite string d of binary prefixes and variable head V = v W₁ … Wₘ, the term d V is β normalizable exactly when d z for a fresh variable z and all Wⱼ are β normalizable. An infinite reduction of d z survives substitution of V for z. Conversely substitute the normalized variable-headed term for z in a normal form of d z. The result is reachable, and no redex is created at a substituted head. This is the [variable-head argument](2026-12-13-stack-normal.md#3-testing-the-binders-above-a-variable).

To test d z, the empty string succeeds. For d = B e open one binder and test b[e z,w]. Only the pieces w and suffixes of e applied to z are needed. They are closed under weak reduction in the sense of Section 2, with **no** bare atom available. Thus every new fork is an application between two open components. A success at a fork gives zero prefixes, because an open word beginning with a binary prefix could only be a whole piece. To compute success use the same strict rules, keeping the actual suffix strings. There are only finitely many of them, and repeating a required ordered pair on a path excludes a finite proof by its height. On success the weak normal form consists of variable-headed applications and pieces with shorter strings. Recurse on those shorter strings. This test uses no oracle.

Finally, in each closed stack test B t, open the first binder and run Section 4 on b[t,z]. On success traverse the actual weak normal form, applying the preceding open test at each variable head with prefixes. Continue into each of its arguments. At a closed stack start a recursive closed test. Bare atoms succeed immediately. If a new closed stack contains an earlier active closed stack literally, reject. Indeed at least one β contraction was taken since that earlier stack. It has returned an occurrence of itself in a context, so one can repeat the reduction there indefinitely.

The procedure need not track a closed operand after it is consumed. For any finite β path M →* N, M has a β normal form exactly when N does, by β confluence in one direction and concatenation in the other. If a subterm of M can reduce forever, the path lifts into M, so nonerasure rules out a β normal form for M and hence for N. Thus on a successful finite computation it suffices to inspect the resulting components. An early rejection based on an actual divergent occurrence is sound even if a later step could consume it.

All closed tests along such a path are on stacks aⁿ r for a suffix r of the original S. By Section 2 this is preserved when moving to another binder body and following an argument of a variable head. On any infinite path choose a subsequence with one fixed r. Two n values would be nondecreasing, forcing exactly the literal containment just excluded. For unary a all these n are zero. Since every other step of the algorithm terminates, this completes the proof.

The remaining weak question is on two arbitrary **closed** stacks. Normalizability of all mixed inputs with erasure, and equality of two divergent inputs even without erasure, are different questions. The reduction does not decide either one.
