# Publication check for the third one-letter decision

13 December 2026 · [A168](../research/approaches/A168.md) · [issue 281](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/281)

The [previous main](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/7b9b76e7d2bc029950f3b318c9b06d05f6f21c8d/paper) contained twelve standalone article pairs. Eleven remain byte-identical. [Comparing one recursive binary combinator](../paper/sole.tex) keeps its author, working-paper notice, date, A4 layout, prior theorems and proofs, references, all 36 earlier link targets and [PDF path](../output/pdf/sole.pdf). The nine additional targets address the Lean declarations at [c5cb6f1](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/c5cb6f116ec142c5d61a81e356fca10c7096df20). The main [TLCA 7 PDF](../output/pdf/tlca7.pdf) is unchanged.

The new Section 8 treats a syntactic class of updates. It includes the calculation in Example 14, the site bounds and the cheaper proof needed to make the bounded search complete. The final page gives the algorithm and Lean coverage. The [independent reading](site-paper.md) led to two changes on page 9. The integrator inspected renders of all ten A4 pages. After the first reviewed edition, only page 9 changed on a second render comparison. The final page 9 was inspected again. The PDF still has 45 distinct link targets. Tectonic reported no overfull boxes or unresolved references.

## Clean reproduction

Use a fresh export of [28c2aa6](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/28c2aa6e6660c00e791c9167dcc995e3344694d4) with Tectonic 0.17.0 and a populated package cache. The bounded build allowed 100 seconds. The standalone source needs no other project files. Omit `--only-cached` to populate an empty cache.

```sh
out="$(mktemp -d /tmp/TLCA-7-site-paper.XXXXXXXX)"
export SOURCE_DATE_EPOCH=1797120000
tectonic --only-cached -Z deterministic-mode -o "$out" paper/sole.tex
cmp "$out/sole.pdf" output/pdf/sole.pdf
```

The clean rebuild matched byte for byte. The SHA-256 values are

* `586cdf97ad211d1be485aa275947ac2c86431351a29a976dfa47f372862d3349` for the source
* `430c917834cc81893f6a3e7d8b901b3e70fe2ef76603615326617dbb47881e17` for the PDF

[Issue 281](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/281) records the public main readback and integration checks.
