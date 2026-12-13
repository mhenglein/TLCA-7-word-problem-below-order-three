# Release checks for the two fixed letters

13 December 2026 · [issue 234](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/234) · [A123](../research/approaches/A123.md)

## Result and scope

[Q004](../research/questions/Q004.md) asks for existence of a fixed pair, with non-erasure preferred. [The paper](../output/pdf/tlca7.pdf) proves it with both arguments present in both bodies. [C081](../research/claims/C081.md) fixes a comparison word. [C082](../research/claims/C082.md) compares consecutive indices. The [mathematical review](pair-paper.md) includes the initial dissent. The [formal review](pair-formal.md) isolates the external Turing simulation. No external peer review or priority claim is implied.

## Paper checks

The [two-letter revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/935ef78a9bb6822feef09f83589900653fd25f55) supplies the main PDF and [editable source](../paper/tlca7.tex). [The prior paper](../output/pdf/three.pdf) and [its source](../paper/three.tex) retain all three-letter results. Relative links about those results were retargeted. The final sentence of Appendix G links to the new solution. The scoreboard address stays [output/pdf/tlca7.pdf](../output/pdf/tlca7.pdf).

Each paper uses only standard packages and inline references. The two changed papers were built separately with Tectonic 0.17.0 from clean source archives. Example for the main file, starting in the repository root with cached packages and Poppler tools installed.

```sh
d=$(mktemp -d)
mkdir "$d/build"
git archive 935ef78a9bb6822feef09f83589900653fd25f55 paper | tar -xf - -C "$d"
(cd "$d" && tectonic --only-cached -o build paper/tlca7.tex)
pdfinfo -url "$d/build/tlca7.pdf"
pdftotext -layout "$d/build/tlca7.pdf" -
pdftoppm -r 96 "$d/build/tlca7.pdf" | shasum -a 256
```

The [hash and comparison receipt](../results/pair-latex-check.json) covers the eight-page and twelve-page papers. The latter was rebuilt from [b5fdc51](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/b5fdc51e817c62d159d81af3d666e88b249dc53d) and its bytes remained unchanged when page 8 of the pair paper was clarified. Both builds were warning-free. Counts, layout text, 96 dpi page images and URL annotations matched the committed copies. All 20 pages were inspected, including the final revisions to pages 1, 3, 6 and 8. The other eight source and PDF pairs match the [earlier receipt](../results/latex-check.json).

The ten PDFs contain 168 repository link annotations to 86 distinct revision and path combinations. At the [combined tree](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/d3c798086ae305719523409c100fd101cf0f4880) each target existed at the indicated ancestor or combined revision and each line reference was in range and nonblank. All 31 linked Lean names in the main paper matched their source lines.

## Source and integration

[The audited commit](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/f5f7964b1b45f34c010506bb3f9aec4d28d6b193) contains the full proof and all registered experiments. The [clean replay](../results/pair-check.json) pins source hashes. Later paper, ledger and review changes leave the Lean source, axiom inventory, scripts, tests and experiments unchanged. See [the formal guide](../formal/README.md) for the proof map and model boundaries.

The integration started from public main [ec315f5](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/ec315f58d8c40ca24bfc0fbc292889b5f97d6807). The original open issue was [221](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/221). Pair work was divided among [222](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/222) through [234](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/234). The separate [simulation task](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/235) and its worktree are outside this integration. No pull request was open at review. Only released pair branches whose exact tips are contained in public main are eligible for retirement. Unmerged work stays in place.

[The release issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/234) is the record for the final public main SHA, workflow results, GitHub file readback and the post-integration branch and issue inventory.
