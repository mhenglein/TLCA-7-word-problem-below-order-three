# A sharp cutoff at the second prefix

13 December 2026 · [A059](../research/approaches/A059.md) · ordinary mathematical proof

Let P x y = b[x,y] be any proper binary atom using both arguments. Write S₀ = P and Sᵢ₊₁ = P Sᵢ. Say a word *normalizes* if its lambda translation has a βη normal form.

**Theorem.** If S₂ normalizes then every Sᵢ normalizes. Consequently the set of normalizing indices is exactly one of

    {0},     {0,1},     all natural numbers.

Every case occurs. For b = (x x) y the first prefix already fails. For x (x (y y)) the first succeeds and the second fails, as [proved here](2026-12-13-stack-normal.md#41-a-right-comb-where-the-second-prefix-fails). For x y all prefixes normalize. Thus the cutoff cannot be lowered.

Combining this result with [the closed table](2026-12-13-stack-domain.md) gives a test on any application tree over P. After testing just S₁ and S₂ for this body, it suffices to know whether the tree has a weak normal form and whether its index is 0, 1 or larger. It does not follow that these three classes suffice to **compute** the weak table.

## 1. The binder calculation

Assume S₂ normalizes. By [the nonerasing argument](2026-12-13-stack-normal.md#1-preliminaries), S₁ normalizes and b contains no literal subtree x x. A fork made only of x would contain such a subtree. Hence every fork contains y.

Recall the [exact open products](2026-12-13-stack-normal.md#2-weak-normalization-on-open-words). Write Cₙ for the closed stack Sₙ, and Oₚ for p copies of P applied to a variable head with any list of weakly normal arguments. Products are partial, defined by finite proofs. We use the following functions on indices.

    Lₙ(p) = index of Cₙ · Oₚ
    Rₙ(p) = index of Oₚ · Cₙ

The record ignores the variable name and its list. Replacing any such variable head and list by another with weakly normal entries preserves success, the output record and the height of the derivation. Induct on a successful product proof. Prefixing and appending leave the record calculation unchanged. At a recursive product use the same body, then induct up its forks. The hypotheses at the smaller product proofs give the same child records and proof heights, hence the same records and height at the parent. Apply the argument in the other direction for the converse. This ignores the contents of a list only while computing the root record. We will check them separately.

A defined result here is always open. L₀(p) = p+1 and Rₙ(0) = 0. To calculate Lₙ₊₁(p) evaluate b on Cₙ,Oₚ. To calculate Rₙ(p+1) evaluate b on Oₚ,Cₙ. All forks must succeed, even those whose result is later hidden at a variable head.

Opening Sₙ₊₁ gives λz.b[Sₙ,z]. Thus its weak body calculation is Lₙ₊₁(0). If it normalizes, this calculation succeeds. Conversely, if S₀ through Sₙ normalize, the calculation succeeds and **no closed component larger than Sₙ** occurs in its result, then Sₙ₊₁ normalizes. This is [the traversal theorem](2026-12-13-stack-normal.md#4-testing-closed-stacks), using success of all inert prefixes. In particular the first β steps from S₁ and S₂ give λz.b[P,z] and λz.b[S₁,z]. Their bodies must weakly normalize by nonerasure, so L₁(0) and L₂(0) exist. In the other direction, if any Sᵢ fails then a larger stack contains a literal copy of Sᵢ. An infinite β path in that copy lifts to the larger term and precludes normalization.

Every successful Oₚ · O_q has index zero. The base case appends at a variable head. For positive p the body contains only open leaves and induction on a finite proof gives zero at every fork. Moreover:

* If b contains y y, the product fails exactly when both indices are positive. The body on Oₚ₋₁,O_q would then require O_q · O_q, which would require itself in a strictly smaller proof. Success with right index zero follows from [the inert prefix calculation](2026-12-13-stack-normal.md#31-in-fact-all-bi-succeed-here).
* If b has no y y, all such products succeed. Induct on p+q, with a zero operand handled as above. For p,q positive the body uses Oₚ₋₁,O_q. At any fork with two leaf children the indices sum to p−1+q, since neither x x nor y y is allowed. Every other fork has at least one zero index from a computed child. Traverse the body from the leaves upwards.

## 2. Two ways to stop the analysis early

Call the closed stacks encountered by the traversal of an open word its stored components. Stop in each branch at the first closed stack, including in nested lists. Two open inputs can only pass on their stored components. Induct on a successful product derivation. All operands stay open, stripping a prefix preserves the lists, and appending an open argument joins their sets of components.

There is a further useful rule when the right operand of Cₙ · O₀ is V = v W₁ … Wₘ. Run Cₙ · z on a fresh variable. Substitute V for z throughout this successful derivation. The steps still apply and no redex crosses a variable head. The result is still weakly normal, with the old W list prepended at every replaced head. Thus the only stored components come from V or from the actual opening of Sₙ on z. When Sₙ normalizes the latter all normalize by the traversal theorem. The record alone would not show this.

If Lₙ(0) = 0 for some n ≥ 1, then Lₙ₊₁(0) = 0. Evaluate b on Cₙ,O₀. Induction up the tree gives O₀ at each fork, since a fork cannot have two x leaves. Its products use only Lₙ(0), Rₙ(0) and two O₀ operands. Any new closed component stored in a variable's list comes from the supplied Cₙ or from the successful computation of Cₙ · O₀. By the two rules just proved, if Sₙ normalizes all these components normalize. Thus normalizability propagates from Sₙ in this zero case. Iterating gives every larger stack.

We can also finish immediately for b = x y or b = y x. The first P is η-convertible to identity. In the second case opening Sᵢ₊₁ yields λz.z Sᵢ, so induction suffices. For the rest assume b has at least three leaves and L₁(0) is positive.

## 3. A body containing y y

Lₙ(p) fails for every n,p ≥ 1 since the body requires Oₚ · Oₚ. For every n ≥ 1 also Rₙ(p) fails for p ≥ 1. The body requires Cₙ · Cₙ at y y, a closed product requiring itself, as in [the closed-index bound](2026-12-13-stack-normal.md#22-finitely-many-closed-indices-on-a-path).

Consequently, for n ≥ 1 with Lₙ(0) positive, evaluating b on Cₙ,O₀ needs only the signs zero and positive. Every fork is open. With a closed left operand the other index must be zero and the result is positive. With a closed right operand the other index must be zero and the result is zero. With two open operands at least one must be zero and the result is zero. No other closed operand can occur at a fork of b since x is the only closed leaf and there is no x x.

At n = 1 these rules succeed by the S₂ hypothesis. At any successive n with Lₙ(0) positive they therefore succeed with the same signs. A zero output is covered by Section 2. The closed components cause no additional failure. Only Rₙ(0) can append a closed operand directly. Each use of Lₙ(0) can copy the stored components of its variable-headed argument and those in the successful opening of Sₙ, as in Section 2. The two-open products can copy existing components but cannot create a new closed one since they use only open operands. This proves the theorem in this case.

## 4. A body without y y

Now every fork contains both variables. In a mixed calculation for Lₙ₊₁ or Rₙ the only closed operand at any fork of b is Cₙ itself. For arbitrary existing lists the following invariant holds. In a successful mixed product with closed operand Cₖ, each stored component in the output is either inherited from the open input or has index at most k. Prefixing the open operand by P preserves the lists. Appending Cₖ at a variable stores precisely that stack. For the inductive step, the body uses Cₖ₋₁ if the closed operand was the operator and Cₖ otherwise. Every fork has an open result because it contains both variables. Induct up the forks. A mixed product at a fork has the indicated closed leaf as its only closed operand. Apply the induction hypothesis to its smaller product proof. Two open operands only pass on existing components by Section 2. This completes the invariant. In particular b[Cₙ,z] has no stored component above n by the same argument on its forks. Thus the binder calculation suffices for the induction on normalizability.

We first show that b must be x t with t a fork. If both children of the root are forks, its output in L₁(0) is zero. The same holds if the left child is y and the right one is a fork. If the right child is y and the left one a fork, both operands again are open. In the remaining case with right child x and left child a fork, L₁(0) ends in an R₀ product. Every defined R₀ product then gives zero. For a positive input its body has a fork on the left and an open x on the right, hence two open operands. All these cases contradict positivity.

For b = x t, t a fork, **every defined Lₙ result is positive, and every defined Rₙ result is zero**. This follows by induction from L₀. The last fork in Lₙ₊₁ uses Lₙ. In Rₙ on a positive input the last fork has two open operands.

### 4.1. No subtree (y u) y

Suppose Lₙ is total. Prove Rₙ total by induction. We have Rₙ(0) = 0. Given totality through p, consider Rₙ(p+1). Induct up the forks of b[Oₚ,Cₙ] to show they succeed with open result, positive only at a fork whose left child is y. A left y uses Lₙ on the open right child. Two open operands always succeed with zero. At a right y the left child cannot be y, by exclusion of y y. If it is x, its index is p. If it is a fork, it cannot have left child y by exclusion of (y u) y. Its index is therefore zero by structural induction. In either case Rₙ is available by the outer induction and gives zero. This proves the induction step.

It follows that Lₙ₊₁ is also total by evaluating its body with these two total functions. Starting at L₀ proves success at all heights.

### 4.2. Some subtree (y u) y

For each n, Rₙ is undefined on every positive input. Otherwise take a shortest successful proof on such an input. At the displayed subtree in b[Oₚ,Cₙ], the fork y u must give a positive output by Lₙ. The application to y then requires the same Rₙ on a positive input in a shorter proof.

To compute Lₙ₊₁ on a given input, therefore, only the sign of the input and the signs on which Lₙ succeeds matter. This is true at n = 0 since L₀ is total. Inductively, a closed left argument invokes Lₙ and returns positive if permitted. A closed right argument requires a zero index on the left and returns zero. Two open arguments always give zero. By induction up b these rules determine success and the output sign.

Let Dₙ be the subset of {zero, positive} on which Lₙ succeeds. We have D₀ equal to both signs and Dₙ₊₁ = T(Dₙ) for the same operation T just described. To check monotonicity, start with sign sets D ⊆ E and an input sign on which the calculation for D succeeds. Induct up its tree. Leaf signs and closed leaves are unchanged. At a fork the child signs are preserved. A lookup in D remains permitted in E with the same positive result. The other two rules are independent of D. Thus every successful subtree still succeeds with the same sign, so T(D) ⊆ T(E). Since D₁ ⊆ D₀, we can apply this at each step. Thus D₀ ⊇ D₁ ⊇ D₂ ⊇ … . Both D₁ and D₂ contain zero by the hypothesis. If D₁ contains both signs it equals D₀ and is fixed. Otherwise it is the singleton {zero} and equals D₂, again fixed. Hence all Lₙ(0) succeed. Section 4's component bound completes the induction.

This is a theorem about one arbitrary nonerasing binary atom, not about different prefixes over a common terminal or about equality of two divergent words.
