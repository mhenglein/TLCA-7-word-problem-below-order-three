# Independent reading of the changing parameter

14 December 2026 · [issue 376](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/376) · [revision read](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/3c87c6c4e1c8e4d8da06f17522bc06e3ffab5a21/notes/2026-12-14-sole-mixed-orbit.md)

A separate read-only Codex reader initially returned **FAIL** and then retracted the objection after checking the substitution. The final verdict is **PASS with presentation clarifications**. The reading concerns a single final occurrence of (y x) y with any intervening list of leaves, including the empty list.

## The disputed square

Let t=(P P) P. The value of t is σF₁. The initial reading claimed that the first product in A(σF₁,σF₁) would be the very square being evaluated. This would invalidate totality. The integrator checked the actual rule and asked the same reader to evaluate the objection again.

    (σa) · b = a · A(a,b)
    (σF₁) · (σF₁) = F₁ · A(F₁,σF₁)
    (σF₁) · F₁ = F₁ · A(F₁,F₁)

The first prefix has already been removed when substituting for x. The prefix sums go from two to one to zero. The reader agreed on rechecking and accepted the two-nonstack argument. The [revised note](../notes/2026-12-14-sole-mixed-orbit.md) and [paper](../output/pdf/requests.pdf#page=2) give the calculation. [A273](../research/approaches/A273.md) tests the square on 301 lists.

## Other checks

The reader accepted the mutual induction for mixed products, the finite names, the zero-column self-reference, confluence with duplicated arguments, the two representative implications and the period proof for the empty and nonempty lists. In eliminating positive-second-index K, the sum of the two indices strictly drops. It is the sum that matters since the second index alone can increase.

The reader requested explicit child notation, rejection of a stack against a rigid request and recursive evaluation of the H and D comparisons outside the parent table. Those points are now explicit. The [branch proof](sole-relay.md) has a different termination argument for several occurrences. Neither result settles [the unrestricted case](../research/questions/Q005.md).
