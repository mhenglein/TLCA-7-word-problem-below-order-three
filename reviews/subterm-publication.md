# Reproduction of the nested-call working paper

13 December 2026 · [issue 305](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/305) · A193 · integrator checks

The [initial draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/b73346245921fcb34f6cb8db63be2eec6c1411d7) and [amended reading copy](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/fea84a867739f7328c967201ba71eb9f2d51fc27) preceded [the revised paper](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/b06096b486b34c3914ef54c04aff904c160015fa). The revision incorporates the independent reading. The example and two tests on page 1 are unchanged. Page 2 specifies the application and call children. Page 3 spells out the least finite closure and the role of doubles. Page 4 distinguishes the two bare cases and derives the strict depth inequality. The [reader's report](subterm-paper.md) records the objection and response.

[Source](../paper/subterm.tex) and [PDF](../output/pdf/subterm.pdf) are a single, four-page working paper. Use a new directory for each build. With Tectonic 0.17.0 and the package cache available, a clean archive of just the source gave a byte-identical PDF.

```sh
base=b06096b486b34c3914ef54c04aff904c160015fa
work="$(mktemp -d /tmp/TLCA-7-subterm.XXXXXXXX)"
git archive "$base" paper/subterm.tex | tar -xf - -C "$work"
SOURCE_DATE_EPOCH=1797120000 tectonic --only-cached -Z deterministic-mode -o "$work" "$work/paper/subterm.tex"
cmp "$work/subterm.pdf" output/pdf/subterm.pdf
shasum -a 256 "$work/subterm.pdf"
```

The PDF SHA-256 is `4feb931906fb5553636c9d729b2294b854ca413d4c42c130c28adbe678464a80`. Tectonic reported no warnings. Inspection of every rendered page confirmed A4, the layout of the statements and cases, readable formulas and references. The document uses 11pt Latin Modern, 3 cm margins and inline references. The seven link annotations target four named Lean declarations, the two earlier papers and [Statman, page 1](https://tlca.di.unito.it/opltlca/problem7.pdf). The six project targets are pinned to [the replayed source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/593bad1a0e6fd8d499896a27a67db318bc670403). The [main paper](../output/pdf/tlca7.pdf) and the other eleven earlier source and PDF pairs are unchanged from [the baseline](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/cc30b21513edbc1d840c1f2d677a00e60a50c3f6).

The [integration issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/304) records the final GitHub readback. No publication outside this repository.
