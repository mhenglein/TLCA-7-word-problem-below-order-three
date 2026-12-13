# Publication check for the growing-prefix revision

13 December 2026 · [issue 266](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/266) · integrator

The [previous edition](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/200cee47331e9cee14e6a052d25677b4d2ec52fc/paper) passed [its own rebuild and link check](mixed-publication.md). Eleven complete LaTeX/PDF pairs are byte-identical. Only [the one-letter article](../paper/sole.tex) changed. It retains the author, date, working-paper status, the previous decision theorem and proof, example, qualifications, references, URLs and all 28 previous PDF targets. The eight added links land on the named Lean declarations in [1ecb2d7](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/1ecb2d7f8275602cf07e39666b125e6ae4e034a0). A small correction makes explicit that only head steps are under discussion before the first split.

Theorem 2 and its proof now address all prefix lengths. Pages 5–7 explain the growth, cost, collision and matching rank. Page 8 checks height before storing a pair. The ordinary example of a different letter on page 6 is outside the Lean statement. Both [the typeset copy](../output/pdf/sole.pdf) and the source link to Lean. The two-letter and simulation PDFs retain their URLs.

## Reproduction

From a clean archive of [c038b4e](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/c038b4e178fc5594c595c3b9aae42162fd0475ae), Tectonic 0.17.0 with its cached packages produced identical bytes within 90 seconds.

```sh
out="$(mktemp -d /tmp/TLCA-7-edge-paper.XXXXXXXX)"
export SOURCE_DATE_EPOCH=1797120000
tectonic --only-cached -Z deterministic-mode -o "$out" paper/sole.tex
cmp "$out/sole.pdf" output/pdf/sole.pdf
```

File | SHA-256
--- | ---
LaTeX | `d1a8735f00f85eef448af9a405fc44e2ed1fb461daf5dbb81ea33fa8e38152a3`
PDF | `da154c9f1facc5014ec0289527d40a9033e474b9f1dc6eff0e4a1292341afcda`

I inspected eight rendered A4 pages, including a repeat inspection of pages 2 and 8 after clarifying head steps and the last-page pseudocode. A render comparison with the previous draft found changes only on those two pages. No overfull boxes or unresolved references remained. The twelve articles contain 66 pages and 241 distinct PDF link targets. Of those 226 are project targets and 15 are retained third-party references. Network availability of external servers is outside this check. See [issue 264](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/264) for the public revision and readback.
