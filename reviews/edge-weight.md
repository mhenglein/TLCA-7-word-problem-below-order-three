# Checking the path weight for an applied first input

13 December 2026 · [issue 271](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/271) · [A158](../research/approaches/A158.md)

The target is the ordinary proof for y (x^m z), with m positive and z one of the two leaves. It uses the verified logical equivalences of the earlier paper. It does not require the candidate stricter proof cost in [A157](../research/approaches/A157.md) or the hypothesis of [A155](../research/approaches/A155.md). The proof of decrease itself is outside Lean.

## Independent reading

The reader reconstructed the [submitted proof](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5f24f7bdbe0ec95444165808fb0ff7c0c724f789/notes/2026-12-13-sole-weight.md) from the trace and cancellation results in Sections 2–4. The reader accepted both choices of z and every positive m. In particular, a long advance has a geometric cost covered by the charge on the unadvanced call. If the advanced result is partial, the only possible advance is the first one from P. This case uses the base charge. The left and right comparisons after one forced step each descend separately. The argument does not assume normalization or a bound on the number of head steps.

Two points needed clearer justification. When both endings are P, apply cancellation to the original pair at rank zero. For z=x, the innermost argument a need not have rank at most s. Account first for the m−1 outer surcharges and then use r(a)=k−2 for the last one. The [revised proof](../notes/2026-12-13-sole-weight.md) makes both steps explicit and defines the nesting convention. The integrator checked the estimate separately for m=1 and s=0. The reader checked those revisions and found no outstanding objection within the stated hypotheses. The reader did not review a Lean implementation.
