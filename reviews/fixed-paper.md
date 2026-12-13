# Independent reconstruction of the fixed sequence theorem

13 December 2026 · [issue 182](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/182) · internal Codex reader and integrator

## First reading

The reader used [Statman's question](https://tlca.di.unito.it/opltlca/problem7.pdf), [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html), the [paper at 454fa31](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/454fa31d01125478ba94c69165ee428b50c97c15/paper/tlca7.tex) and its sources, without opening Lean or older reviews. The reader questioned Appendix C. They thought both values of the selected multiple would give G₁. They also requested a fuller explanation of closure under reduction inside the operator and a check of the link revision.

## Disagreement and resolution

The adverse calculation inadvertently dropped G₁ from the operator. The actual true branch of ((¬B) G₁) U has (T₁ G₁) U, which reduces to G₁ U. With U = G(6m+1), cancelling one T leaves G G(6m), exactly F(6m). This gives G(7m+1). The false branch has (T₂ G₁) U and yields T₉ U, hence G(6m−7). Applying T(6m−7) gives G(m+9) and G₁ respectively. Eight conditional decrements give the required G(m+1) and G₁.

The reader recomputed both branches and withdrew the objection. We split the operator and argument into separate columns in [the revised proof](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/56e805e80615e622696f959ac0100a2614a08d05/output/pdf/tlca7.pdf). Page 2 now writes out substitution of the two powers of A and identifies the right child of a common reduct. This is an explanation change. No change to the selector or to its proof was needed.

## Second reading

Still without Lean, the reader checked the revision. They recovered the eight values 9,9,12,15,17,16,15,14 for d and T₂₅,T₂₄,T₂₃,T₂₂,T₂₃,T₂₂,G₈,G₁₂ for F. They obtained the six-to-seven recurrence, both progressions used by the arithmetic, and the row identity. They checked the branch translation against Dudenhefner, Minsky's input encoding for a fixed machine, clipping, clearing both counters and the parity argument. No remaining mathematical or scope objection was reported. The reader left link and PDF verification to the integrator.

## Integrator readback

The revised PDF was rendered from the revised TeX with Tectonic 0.17.0 without warnings. The target revision of all 27 Lean links is [eab60df](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/eab60dff4674945a36d76e298267cd56533f5260/formal). Each line matched its declaration, using the PDF annotations, the TeX and git objects. [The clean receipt](../results/fixed-check.json) names that same revision. Later edits to the paper and notes do not change the linked objects. See [A079](../research/approaches/A079.md).
