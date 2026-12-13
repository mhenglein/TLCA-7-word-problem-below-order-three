# Reading the successor obstruction

13 December 2026 · [issue 42](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/42) · [revision c9e4102](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/c9e4102)

The independent AI reader found the main obstruction plausible. They requested two repairs.

1. Confluence must be applied to the particular partially contracted stack, since its invariant need not hold for the original input. The revision spells out the conversion from that stack to the proposed successor and invokes Church-Rosser on those two endpoints directly.
2. An abstraction containing a free x is outside C012 as stated. The revised comparison proves the extension by a finite set of inert constants, including their treatment under binders, in agreement with the abstract part of [A015](../notes/2026-12-13-bare-k.md). This comparison is separate from the main obstruction.

The reader also asked for precision about erasure. The joint invariant concerns membership of x in the free-variable set under the stated condition on **every** abstraction. It says nothing about preserving the number or identity of occurrences. An unconstrained constant function could erase its only x.

The reader found no counterexample to the extraction premise or the two scope examples. The integrator checked the revisions and the related unrolling argument in Statman's CMU 88-33, PDF pp. 6–8. The result does not decide existence of a representation on a restricted set of closed inputs.
