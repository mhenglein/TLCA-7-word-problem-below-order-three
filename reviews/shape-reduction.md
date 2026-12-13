# Checking the reduction to a single atom

13 December 2026 · [issue 136](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/136) · independent mathematical review

The reviewer rejected the [first version](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5288fae79fcbc34cfe45d15ff03e6c3afd131228/notes/2026-12-13-shape-reduction.md). It used z first for the stored word of a partial and later for the entire recovered word. Reading both as the former would be incorrect. With p = P_I, u = p p, T(y) = y y and S = T∘T the two input words T(u) and S(p) are identical. The recovered stored word is just p. Using it in T would compare a partial with an H word.

The [revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/5c5da741609d2e335ade97a44edeb943985cc1a8) names the entire recovered word W and returns W = p z in the partial case. It records the example and gives the decrease for old and new extras, states and stored words. The reader rechecked that u ≡ W reduces here to p ≡ p and that the pure query T(W) ≡ S(p) succeeds. The final verdict was PASS conditional on [recovery](../notes/2026-12-13-shape-recovery.md). The reader accepted the strict decrease and the separate finite extraction of W, and requested one final wording change. For the leaf case W is now explicitly a candidate, with the head checked by the direct comparison.

The proof covers only the displayed binary family. The [reviewed reduction](../notes/2026-12-13-shape-reduction.md) needs one single-atom algorithm uniform in A. Its Sections 1 to 3, including the factor result, do not use the disputed extraction in Sections 4 and 5.
