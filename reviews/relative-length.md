# Review of the relative length theorems

14 December 2026 · [issue 415](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/415) · [source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/7c919b982894972af3fc54f6b8ee83f03bf37090/formal/FrontierResearch/RelativeLength.lean) · [replay](../research/approaches/A304.md)

**Pass for the abstract statements.** The independent reader compared the actual definitions, proofs and controls with the note and the verification section of [the article](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/1e601b4010087778519a415b9feb24ea50c13834/paper/length.tex). The integrator corrected the parent revision link in A302 and made the exceptional projection explicit there. The formal source is unchanged.

* A view needs only preservation of the numerical weight and closure under the left projection. No right projection, equivalence laws or decision procedure are postulated. A span reaches a literal endpoint. It permits intermediate increases but requires every earlier weight to exceed the endpoint weight.
* Length compares two starts related to a common representative and spans to the same endpoint. Offset allows unequal endpoint parameters. The supplied relations x to u and y to v force j=k+i. The index test uses d positive. The short test uses the supplied upper bound and the strict lower inequality.
* Ignoring the Boolean coordinate gives distinct representatives. The counter examples witness the premises and the failed match. At its fixed point the strict condition prevents a spurious positive length.

The index formula agrees for d≥1. To instantiate the view, fix the exceptional constants under projection, use actual left choices elsewhere and supply the weight and the three spans. The [concrete proof](../output/pdf/length.pdf#page=13) still has to verify the products, exceptions, lengths and termination. Neither the example beyond the grammar nor the general question is decided by these abstract Lean statements.
