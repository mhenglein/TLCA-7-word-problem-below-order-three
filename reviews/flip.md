# Review of the stack lookup

13 December 2026 · [issue 26](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/26) · [proof](../notes/2026-12-13-flip.md)

An independent AI reader objected to the low-depth induction at 24338db. A swap can expose a lower stack at an arbitrarily large constant depth. The reader also requested the precise order on approximations, monotonicity when the operator changes, fixed points of exact answers, and preservation of prescribed P applications by the model extension.

The reader rechecked 44778a6. They found the main objections addressed by Sections 3.1, 4.1 and 6, conditional on the earlier Lark operations. They still requested an explicit lemma that repeated squaring preserves the set of available operands. The integrator added this before the fork induction. It uses induction first on V count, then on the number of squarings. The reader did not review that final paragraph.

The integrator checked the case b w for b x = x x x and w = V₀(C(b)). It recurs on the same key. D D for D x y = x x instead adds a binder on each call. The [independent finite tests](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/8b9700d48de74278b26c81e174599cdf42f3035a/experiments/flip/check_flip.py) distinguish them. This is separate from a correctness proof and does not certify the entire fragment in Lean.
