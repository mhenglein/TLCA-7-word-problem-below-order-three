# Verification of the repeated-argument paper

14 December 2026 · [A228](../research/approaches/A228.md) · [issue 340](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/340) · integrator checks

## Original decision proof

The [reviewed edition](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/e7e788195d1c0bcb123876f0af403f28b8123b62) contains the [editable standalone source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/e7e788195d1c0bcb123876f0af403f28b8123b62/paper/copies.tex) and its [four-page working paper](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/e7e788195d1c0bcb123876f0af403f28b8123b62/output/pdf/copies.pdf). All references are inline. Tectonic 0.17.0 in deterministic mode built the isolated source without warnings and produced an identical PDF.

```sh
base=e7e788195d1c0bcb123876f0af403f28b8123b62
out="$(mktemp -d /tmp/TLCA-7-copies.XXXXXXXX)"
git archive "$base" paper/copies.tex | tar -xf - -C "$out"
SOURCE_DATE_EPOCH=1797120000 tectonic --only-cached -Z deterministic-mode -o "$out" "$out/paper/copies.tex"
git show "$base:output/pdf/copies.pdf" | cmp "$out/copies.pdf" -
shasum -a 256 "$out/copies.pdf"
pdfinfo -url "$out/copies.pdf"
```

PDF SHA-256 `8fc6b6187eaf0371ddf9dc629db84a721a2e066f67a90ed8842a546e8c64f46c`. All four A4 pages were rendered and inspected. The source uses 11pt Latin Modern and 3 cm margins. The first page states the theorem and proves the transfer to weak steps. The second and third give the constructors, examples at three and two copies and the mixed computation. The last gives both orders for the stack equations, the proof, formal boundary and references.

There are five URL annotations. The external one goes to [Statman’s problem](https://tlca.di.unito.it/opltlca/problem7.pdf). The other four are fixed at [the preceding public revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/4730b8c13b2ac2c25375763941dc5ea803a7ce8b). They reach [Traces.open_iff](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/4730b8c13b2ac2c25375763941dc5ea803a7ce8b/formal/FrontierResearch/Traces.lean#L177), the two-letter paper, the four-rules paper and the stack table. [Issue 342](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/342) records the final SHA, checks and readback. The paper presents an ordinary decision proof.

## Lean verification section

[The updated source](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/cd323b309f6fbaf4c4d91fb80a239b5795a38864) changes only the verification section of the [LaTeX](../paper/copies.tex) and the matching [PDF](../output/pdf/copies.pdf). Repeat the commands above with `base=cd323b309f6fbaf4c4d91fb80a239b5795a38864`. The isolated deterministic build again matched the tracked PDF, SHA-256 `43ee49891f4720a1e8b2d04213804da59bada34226f89d155979415d72239b63`. Rendering at 882 pixels on the long edge gave byte-identical page images for pages 1–3. Page 4 was inspected again. The original five annotations remain and the three added links point to [the theorem](../formal/FrontierResearch/SolePrefix.lean#L148), [positive example](../formal/FrontierResearch/SolePrefix.lean#L169) and [negative example](../formal/FrontierResearch/SolePrefix.lean#L233) at [the reviewed revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/b6d3194a6d8cc9e68b9e64e5e5f9c586395c6bda). The value algorithm has an ordinary proof. See [A236](../research/approaches/A236.md) for the replay and [issue 348](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/348) for main and public readback.
