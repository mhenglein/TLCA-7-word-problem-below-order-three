# Publication review of the twelve articles

13 December 2026 · [issue 249](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/249) · internal review by the integrator

The source baseline is [5f7b6a9](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/5f7b6a9d9e0fe9ae84d4980198f2e9f154e256d7/paper). It includes both new articles before typesetting. The [new edition](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/5a4f5503df02fd313a8c6bb20510446feebde296/paper) preserves the twelve editable inputs, author credits, internal references and published paths. Each article has A4 pages, 11pt Latin Modern, 3 cm margins, numbered results with proofs, references and a separate verification section. The earlier arity and finite separation papers now point to the later solution. The one-letter work is partial. The numerals article remains a candidate.

The comparison retained each occurrence of inline and displayed mathematics after ignoring line breaks, spacing, alignment, proof-ending squares and a typeface change. This was a check on editing, without treating a formula comparison as proof verification. Prose changes include the one-letter reader's clarifications and the distinction between the external and checked simulation. No old PDF link target disappeared. We checked 205 distinct repository URLs, including pinned file paths, line ranges and Lean declaration starts. The other 15 distinct targets are references to external sources. Their original destinations were preserved. Availability of third-party servers is separate.

Rebuild from an empty output directory in a fresh archive of that edition. On Tectonic 0.17.0 with its cached packages, the following check passed for all twelve.

```sh
export SOURCE_DATE_EPOCH=1797120000
out="$(mktemp -d /tmp/TLCA-7-articles.XXXXXXXX)"
for f in paper/*.tex
do
  tectonic --only-cached -Z deterministic-mode -o "$out" "$f" || exit 1
  name=$(basename "$f" .tex)
  cmp "output/pdf/$name.pdf" "$out/$name.pdf" || exit 1
done
```

All 63 pages were rendered and inspected. The serial rebuild used a 90-second limit per article. All twelve files matched byte for byte, including text and link annotations. No TeX overfull boxes or unresolved references remained. The [receipt](../results/sole-publication.json) gives the page counts, distinct URL counts and SHA-256 digests. [Issue 245](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/245) records the public tree and checks. This review concerns presentation and reproducibility. See the distinct [mathematical](sole-paper.md) and [formal](sole-formal.md) reviews.
