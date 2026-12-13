# Publication check for the revised one-letter article

13 December 2026 · [issue 257](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/257) · integrator

The [preceding edition](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/ac5de2713bc518c478082d3a32372e181c163f4a/paper) has a [twelve-article reproduction record](sole-publication.md). Comparing against it leaves eleven pairs of files byte-identical. Only [sole.tex](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/200cee47331e9cee14e6a052d25677b4d2ec52fc/paper/sole.tex) and [sole.pdf](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/200cee47331e9cee14e6a052d25677b4d2ec52fc/output/pdf/sole.pdf) changed among the paper files. The new working paper retains the author, date, URL, earlier unary result, example, qualifications, references and the 15 earlier PDF link targets. The 13 added targets name Lean declarations at [56e669a](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/56e669a84b5278c334ebe1dc1a9697d386924ade). I read back each declaration at its linked line. The article now gives the wider grammar, the separate cancellation theorem, an explicit cost lemma and closed search pseudocode. See the [reader's report](mixed-paper.md).

From a clean archive of [f9eeba7](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/f9eeba7d461de6033217160a40cdb56dc9c2a95d), Tectonic 0.17.0 with cached packages produced an identical PDF within the 90-second limit.

```sh
out="$(mktemp -d /tmp/TLCA-7-mixed-paper.XXXXXXXX)"
export SOURCE_DATE_EPOCH=1797120000
tectonic --only-cached -Z deterministic-mode -o "$out" paper/sole.tex
cmp "$out/sole.pdf" output/pdf/sole.pdf
```

File | SHA-256
--- | ---
LaTeX | `68e8e38b60c978c15283a7b1fbaadd2cfcd67741aa60fb8feb0a6efbdc28e0c6`
PDF | `cf35be02bb913e9f41f165b8e22cb306799dda703fe2f8681a7f346e6cc0070a`

All six A4 pages rendered and were inspected. There were no overfull boxes or unresolved references. The twelve articles now have 64 pages and 233 distinct link targets, 218 within the repository and 15 preserved external sources. This check covers the link destinations in the documents. It does not assert availability of third-party servers. [Issue 257](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/257) records public readback and CI separately.
