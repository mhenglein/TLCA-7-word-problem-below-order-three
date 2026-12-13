# LaTeX publication check

13 December 2026 · integrator check of [24370bf](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/24370bf134c47688f3b589751b0aa36e215c9101) · [issue 196](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/196)

The current paper and eight earlier notes have separate editable sources. All nine use inline references and standard packages. None requires a project-local figure, style, generated text or bibliography file. The [README](../README.md#papers-and-build-instructions) identifies the current proof, earlier notes and proof candidate. The [independent paper reading](fixed-paper.md) and [formal review](fixed-formal.md) cover the stronger result. This check concerns reproduction and links.

The clean source was a git archive of the paper directory alone. For the new appendix in [4c43f8b](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/4c43f8b8ab534801fce1a842cd2ea4b7ae855019) I repeated the clean build for the revised paper. The remaining eight pairs are byte-identical to their earlier verified versions. I compared the first seven page renderings with the previous edition and inspected the new page. See [the blind review](diagonal-paper.md) for the revisions. Tectonic 0.17.0 built one file at a time from cached packages with a 75 second limit per file. All nine completed without warnings. To repeat the build with those packages cached, run from the repository root.

```sh
set -e
work="$(mktemp -d)"
mkdir "$work/build"
git archive HEAD paper | tar -xf - -C "$work"
for src in "$work"/paper/*.tex; do
  tectonic --only-cached -o "$work/build" "$src"
  name="$(basename "$src" .tex)"
  for variant in "$work/build" output/pdf; do
    pdf="$variant/$name.pdf"
    pdftotext -layout "$pdf" - | shasum -a 256
    pdftoppm -r 96 "$pdf" | shasum -a 256
    pdfinfo -url "$pdf" | shasum -a 256
  done
done
```

For each pair the extracted text and the concatenated 96 dpi PPM page streams were identical. Page counts and the URL annotations with their page numbers also agreed. The recorded comparison sorts annotations and ignores spacing in the pdfinfo listing. The [receipt](../results/latex-check.json) includes source and published PDF hashes. It records visual equality with the named renderer. PDF creation metadata may change on rebuild.

I inspected all 40 rendered pages across the two checks for clipping, extra pages, broken displays and missing text. I found no visible layout defect. The 103 project links in the PDFs resolve to 52 revision and file pairs. Pinned revisions are ancestors of the checked main revision. Every referenced line exists and is nonempty. The current paper's 34 Lean labels match the named declarations. The initial link checker tried to decode a linked PDF as text. Checking git objects as bytes resolved that error. The test does not promise availability of third-party sites.

See [the revised publication](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/202) and [the original issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/196) for the public branch and content readback. This requirement remains in [the plan](../research/PLAN.md#publication-requirement).
