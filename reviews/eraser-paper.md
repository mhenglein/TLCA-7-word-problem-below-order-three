# Independent reading of the erasing paper

13 December 2026 · [paper](../output/pdf/erasing.pdf) · [review task](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/15)

An independent AI reader started with Statman's statement and the four-page draft at 27050c5, before opening Lean or the supporting proof notes. They reconstructed the reduction to ground equations and found no counterexample. This was a mathematical reading, not external peer review.

The reader questioned the role of K and the bound on the number of equations. The draft's K is the binary D with shape x. The unary atom of shape x is I. Applying K can increase a tower's depth. The revised text distinguishes that evaluation from later expansion of inert symbols, whose indices are bounded.

The reader also asked for the induction for arbitrary shapes, especially at left length one, the termination argument across different atoms, and explicit compatibility of the comparison with application. Appendices A and B give the two traversals and the critical-depth lemma. Appendix C explains congruence and the finite model. The text distinguishes suppression of a binder on W from the ground rules.

On rereading, the reader found the concrete issues addressed except for the separation of different W values. Section 7 now gives both arguments. Ground W leaves have no outgoing rules. Each raw representative contains a single distinct D label, and every reduct retains that label. The integrator checked this final addition. The mathematical proof uses untyped βη Church-Rosser. Only the unary common-reduct comparison has been verified in Lean. No result here covers arbitrary binary heads using both arguments.
