# Reading the repeated-argument decision proof

14 December 2026 · [A229](../research/approaches/A229.md) · [issue 341](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/341) · independent internal Codex reading

The reader used the original question, the [standalone article](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/c5abe65c54dce819a4a763d9fde816b4b421ecb8/paper/copies.tex) and the cited [four rules](../paper/head.tex) before any Lean, companion proof or review. Verdict for the fixed-d family [C119](../research/claims/C119.md) was favorable. The wider single-letter question remains open. This is a mathematical review.

* A weak reduct of s z has final argument z with kd arguments. Thus the number of removed prefixes agrees at any common reduct. Restoring these prefixes gives a common weak reduct of the original words. Every other case follows by induction on the four-rule proof.
* In the product, evaluate two nonstacks before mixed pairs. Use the sum of prefix counts and put left ω last at each sum. At left ω with a positive stack on the right, the inner product is already available at that sum, then only two-nonstack operations remain.
* At d=1 the two ordinary entries N(1,0), N(1,1) give n₂,n₃. N(2,0) and N(1,2) form the exceptional cycle. Both give ω. The order through maximum three and the induction from four cover the full table.
* At d=2, ω applied to ω gives E, while application to E or n₀ gives L(E). The representative equation T P ≡ T ((P T) T) ≡ T (T T) checks the boundary. The block length matters.
* At d=3 the reader obtained K * ((K * (K * K * K * K)) * K). In general the entry N(1,0) first builds exactly the substituted tree C. A proper subtree cannot equal C, so the exceptional return happens only at the last constructor. Its representative converts to Q. For maximum m≥2 the zero column uses the entry (m,m−1), which uses the preceding diagonal. The other positive entries are available in order.

The reader requested an explicit exceptional table, a lexicographic order, the arbitrary-d constructor formula and prominent scope. [The revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/504b064cbaed63b70ef06d881eb5233da4cbaac4) gives all three calculations on pages 2–3 and retains the fixed-letter scope at the start. The integrator checked the formula against the two substitutions at d=3 and general d and made weak reduction explicit following [the source reading](copies-source.md). No mathematical objection remains.
