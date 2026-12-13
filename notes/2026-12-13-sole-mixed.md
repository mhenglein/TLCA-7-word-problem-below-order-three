# A mixed update with a finite comparison graph

13 December 2026 · [issue 256](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/256) · [A144](../research/approaches/A144.md)

Consider the single letter P x y = (x x) B(x,y). Build the permitted updates B as follows.

1. Any tree of y leaves is permitted, including the leaf y.
2. The mixed tree y x is permitted.
3. If L is a permitted application, append x or any permitted tree as its next argument. Thus L x and L T are permitted.

These are finite syntactic rules. For example (y x) y and (y x) ((y y) x) are permitted. The outermost operator of y (y x) is a leaf, so this update is excluded. No occurrence of x is a new letter in the alphabet. It stands for the first input of P. Both arguments are used by P.

**Theorem.** One total procedure takes a permitted B and two arbitrary closed P-trees. It decides βη equality, even for two divergent inputs. See [SoleDecide.mixed_correct](../formal/FrontierResearch/SoleDecide.lean). The proof reuses the original implementation. [C087](../research/claims/C087.md) is now a specialization.

## Why the clauses still work

For the leaf y use η. In the other cases use the open proof rules and costs from [the earlier paper](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/ac5de2713bc518c478082d3a32372e181c163f4a/output/pdf/sole.pdf). Every permitted fork starts at y. Thus rank, separation of partials from saturated words, the clock bound and the first split at an operator of rank above one all apply. One expansion of P a u supplies the children a a and B(a,u). The two children are sent separately to the search.

After a fresh test of P a against P c, a first split either gives the original inputs, repeats the comparison at lower cost, or gives a cheaper comparison of a a and c c. Moving just one side would change the positive rank of the final argument from its starting value zero. In the last alternative the final arguments B(a,z) and B(c,z) can differ. It would be wrong to assume they agree syntactically. Instead [diagonal cancellation](2026-12-13-sole-cancel.md) recovers a ≡ c from a a ≡ c c and justifies this alternative by congruence. Keep the alternative in the search. Only soundness uses cancellation. Completeness still uses the cheaper proof produced by the actual split. Likewise try the original bounded clock pairs rather than forcing the new single-residual test to preserve proof cost.

## Why the search terminates

Write h for tree height measured in edges. Take K as the largest height of B and the two inputs. For a fork update, K ≥ 1. Maintain, for **every subtree w** of each requested side,

    h(w) ≤ K(r(w)+1),    and    h(P a) ≤ K whenever w = P a.

Initially every subtree has height at most K. Subtrees preserve the invariant. Doubling does too. If the input is bare the double has height one. Otherwise it raises the rank by one, adds one to height and creates a saturated root.

The key additional bound is h(a) < K whenever a step uses P a u. Indeed P a is already a subtree. Suppose h(a) < K and u satisfies the invariant. For each permitted subupdate T of B that is a fork, T(a,u) has rank strictly above r(u), even if u is bare. Its height is at most max(h(a),h(u)) + K, giving the required first inequality. Verify the second by induction through the grammar. A tree of y leaves on a bare input has height at most K. On a non-bare input every new application it creates is saturated. For y x the only possible new partial is P a, which has height at most K. Appending a further argument to an application cannot make a partial. The argument is either a itself or satisfies both bounds by induction. This proves [guard](../formal/FrontierResearch/SoleMixedBound.lean). It also handles every iteration F(u) = B(P,u), since h(P) = 0.

If the common rank exceeds K+1, neither operator is partial or bare. Split immediately. These preparatory splits decrease actual height. All stored vertices have height at most K(K+2) on either side. Only finitely many pairs satisfy this. Reject a repeated pair along a path. As in the unary proof, one successful alternative has children of strictly smaller minimum proof cost, so this rejection is complete. Rebuilding gives soundness.

## Controls and boundary

Take B = (y x) y, R = P P. Then R P steps to R (R P). The calls on P (P P) and (P P) P have equal rank but differ by the partial versus saturated distinction on their states and the equal-rank splitting theorem. Both answers are formal theorems and executable checks. There is no limit on the input shapes.

In [A137](../research/approaches/A137.md), B = (y (y x)) y introduces P (P a) on a bare argument. This may exceed the partial bound. The new cancellation theorem handles the specific chain in that example. This proof does not cover all comparisons for that B or settle [Q005](../research/questions/Q005.md).
