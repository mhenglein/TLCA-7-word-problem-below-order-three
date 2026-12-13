# Review of the critical depth

13 December 2026 · [issue 12](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/12)

The integrator checked the depth calculation in the [proof](../notes/2026-12-13-erasing.md) against the [executable comparator](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/0542d6acf0a1d0cd81b2bfc96da71002479ef2e1/experiments/erasing/compare.py). The first proposal treated x and x x as the only exceptional last arguments when the left length was one. The repair includes every right comb. The rule for a value W is justified by finite conversion, without equating the W symbols for different erasers. The critical finite lookup removes exactly one C from the traversal before recording its inert equation.

[The finite check](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/0542d6acf0a1d0cd81b2bfc96da71002479ef2e1/results/erasing.json) is separate from a mathematical review. It does not prove correctness outside its bounds.

The independent AI reader found no concrete counterexample. They requested explicit treatment of the depth-two induction, possible cycles in the Z readback, separation of different W labels, and completeness for finite ground equations. The revision spells out the structural induction and the separate readback map, then proves ground joinability and uses evaluation into the quotient to distinguish W values. The last step needs the forward-image proof from the earlier fragment, extended to D. The finite test alone would not justify it.
