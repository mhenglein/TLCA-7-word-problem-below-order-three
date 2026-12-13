# Readings of the closed numeral argument

13 December 2026 · [revision 3714d1e](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/3714d1e) · [argument](../notes/2026-12-13-numeral.md)

Both independent AI readers initially objected to identifying a bare prefix as an available suffix. This objection would be valid if applied to an arbitrary intermediate partial application. The proof only makes that inference at the final unsaturated head and only in the split case.

## First objection

[The first reader](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/44) took A x y = x y, P′ x y = y (x x), H = P′ F and g = A H. As written H reduces to λy.y I, not N₁. Nevertheless g g does give I. Its weak head steps are

    g g → H g → g (F F) → H (F F) → (F F)(F F) → F F.

The final application splits at F, which belongs to S(g). Indeed g is a stack over F with prefixes A and P′. The internal prefix P′ never needs to belong to S(g). If P′ was intended to mean the paper's P, the same distinction applies. The reader reported a gap. The integrator disagrees for these reasons. This record does not attribute a retraction to that reader.

## Second objection and response

[The second reader](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/45) used the paper's P x y = y x (x x) and g = P F. They argued that F could not appear in a chain over a unary atom. But the first chain step can omit the new variable. From I this gives λz.I, which is F. The [revised argument](../notes/2026-12-13-numeral.md) includes the literal chain and the full head calculation. After seeing them the reader withdrew the counterexample.

That reader requested two clarifications. The revision explains by induction why a completed argument is never used as input to another name instruction. It also spells out the effect of cutting the chain at the largest relevant index. The reader found no further counterexample to the head argument. A bounded search reported by the reader is not used as evidence for a negative result.

## Independent check of the nonlinear case

The integrator supplied a second proof that works for every reduction order. An innermost abstraction with a repeated variable cannot be the last source of nonlinearity lost by a contraction. [Issue 48](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/48) tracks the Lean check of this step. The larger numeral argument remains an ordinary proof candidate.
