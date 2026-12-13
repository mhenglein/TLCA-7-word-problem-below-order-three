# Why four states work for one binary atom and no fixed number works for two

13 December 2026 · [A060](../research/approaches/A060.md) · ordinary mathematical proof

A bottom-up test assigns a state to each atom and computes the state of an application by a fixed function of its two child states. Membership is decided from the final state. The number of states must be finite. A nondeterministic variant would not change the result. One can use the set of all possible states as a deterministic state, by taking all permitted transitions between the two child sets.

**Theorem.** For each proper binary atom using both inputs, four states suffice to recognize weak normalizability and βη normalizability on trees over this one atom. The table may depend on its body. But with just the following two such atoms, neither property has a finite bottom-up test.

    T x y = y x
    P x y = (x (y y)) x

Even asking whether the lambda translation is βη-convertible to the one fixed term P P has no such test. All distinguishing products below have the same terminal atom P on both sides.

## 1. The test for one atom

Call the input atom B and write S₀ = B, Sᵢ₊₁ = B Sᵢ. Use the [closed table](2026-12-13-stack-domain.md). For a body xᵏ y or y x all words weakly normalize and all stacks normalize below binders, as seen in [the proof for one atom](2026-12-13-stack-normal.md#31-in-fact-all-bi-succeed-here) and by opening a y x prefix over U to λz.z U. A single accepting state works. This exception matters since the exact stack calculation for T can distinguish arbitrarily large indices.

For the other bodies take four states, namely undefined, 0, 1 and 2 or more. At a leaf return 0. Propagate undefined at either child. On defined states use the following rules.

* A 0 on the left increments the right state with saturation at 2.
* A positive left state on a body that is not a right comb always fails.
* For xʳ (y x), r ≥ 1, a positive left state succeeds precisely for left 1 and right 0 or 1.
* For yᵏ x with k ≥ 2 and for yʳ (x y) with r ≥ 1, a positive left state succeeds precisely on right 0.
* In the remaining cases a positive left state succeeds precisely for left 1 and right 0.

Every success with positive left state has output at least 2 by the exact formulas. Hence the four states give exactly the truncated result. Weak normalization accepts every defined state. By [the two-prefix cutoff](2026-12-13-threshold.md), βη normalization accepts 0 and only those further states whose representatives S₁ or S₂ normalize. Test those representatives by [C049](../research/claims/C049.md). An undefined input cannot normalize in lambda calculus by nonerasure.

The state bound is sharp for weak normalization. With B x y = x (y x), the four reachable states have pairwise different behavior in application contexts. An undefined word already fails by itself. At left states 1 and 2 use right 0. A left 1 succeeds and 2 fails. To separate 0 from either other defined state use right 2. An example of undefined is S₂ S₀.

## 2. Two prefixes cancel

Write Tⁱ A for i copies of T applied successively around A, to the right. For any A,B,

    (T A) (T B) → (T B) A → A B.

Hence on (Tⁱ A) (Tʲ B), subtract the smaller index from both arguments. For i = j the result is A B. For i > j a further step gives B (Tⁱ⁻ʲ⁻¹ A). For i < j the result is A (Tʲ⁻ⁱ B). The steps are weak and each translates to β contractions.

## 3. A fixed divergent term

Use A = B = P. For i = j or i = j+1 the result is P P. In lambda calculus

    P P → λz.P (z z) P →* λz.(z z) (P P) (z z).

The closed P P has reappeared. Repeat there to obtain an infinite β path. Since both atoms use both arguments, the [nonerasing result](../sources/bibliography.md#nonerasing-reduction-and-normal-forms) excludes a βη normal form.

For every other pair of indices the result is P (Tᵏ P) with k ≥ 1. Put U = Tᵏ P. We have

    P U → λz.U (z z) U →* λz.(z z) (Tᵏ⁻¹ P) U.

Both remaining stacks over P normalize. The bare atom is β normal and T V opens to λw.w V, so this follows by induction. The displayed variable head remains inert. Thus the product has a β normal form and therefore a βη normal form. In particular

    (Tⁱ P) (Tʲ P) ≡ P P   if and only if   i = j or i = j+1.

The converse uses confluence and the absence of a normal form for P P. All these products are weakly normalizable, even the divergent ones.

Suppose a finite bottom-up test existed for either βη normalization or equality to P P. Choose i < h with the same state for Tⁱ P and Tʰ P. Append Tʰ P as right operand to both. The first product normalizes and the second does not. Only the second is convertible to P P. Their computed states coincide, a contradiction for either test.

## 4. A separate obstruction for weak normalization

Now take A = P (P P), B = P. At i = j the reduced product A P has no weak normal form by [the non-comb row](2026-12-13-stack-domain.md#2-a-fork-used-as-an-operator). Indeed its left index is 2 and the body of P has a fork as operator. Alternatively its first step gives ((P P) (P P)) (P P). No positive left index has a finite proof since the indicated internal fork would require a smaller such proof. Uniqueness of the strict partial evaluation, or weak confluence, excludes a normal form along any other path from the original product.

For i > j the reduced product P (Tⁱ⁻ʲ⁻¹ A) is a literal stack and is weakly normal. Pick two left indices i < h with equal states for Tⁱ A and Tʰ A. Append Tⁱ P to both. Only the second product weakly normalizes. Thus no finite bottom-up test works even on products of two stacks with common terminal P.

## 5. Equal suffixes do not give a monotone stopping rule

[Independent attempt 149](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/149) tested two shortcuts for closed stacks. Keep T and use J x y = y (x y) in place of P. The common terminal will now be T. Here are both traces with every operation shown.

Put p = J T, q = T p and r = T q. Then

    p p → p q → q r → r p → p q.

At each stage the two operands are stacks. Only the root can contract, so there is no weak normal form. A repeat of the full active product suffices for rejection.

Now put D = T T, E = T D, U = J D and V = T U. These are stacks too. The three right-argument calculations needed below are

    D V → V T → T U = V,
    D U → U T → T (D T) → T D = E,
    D E → E T → T D = E.

Consequently the strict computation succeeds, as witnessed by

    (J T) U → U V → V (D V) →* V V → V U → U U
            → U (D U) →* U E → E (D E) →* E E → E D → D D → D T → D.

At the calls (U,V), (V,V), (V,U) the earlier products are still waiting for their results. The calculation of D V is already finished when (V,V) is called. Removing the longest initial run of T from each operand leaves U in both slots at all three calls. The run lengths are (0,1), (1,1) and (1,0). The second pair is componentwise larger than the first, and the third smaller than the second. Either comparison used alone to reject a later call at the same suffixes would reject this success. The [open stopping rule](2026-12-13-stack-normal.md#23-the-stopping-test) used a variable head, an essential distinction. This example leaves other possible termination tests open.

## 6. Limits

This is an obstruction to using one finite table on the full input language. Comparing two integers after reading both operands decides the family in Section 3. In [Q003](../research/questions/Q003.md) a new table may be chosen for each failed equality. The argument here does not rule that out. Nor does nonrecognizability by a finite automaton imply undecidability.
