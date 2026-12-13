# Verification of the working paper on one-sided calls

13 December 2026 · [issue 322](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/322) · A210 · publication checks by the integrator

The [first draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/5972c6f400a51442a6510b6c6b5aaf1c89df71b7) preceded the mathematical review. The [revised reading copy](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/b32fe00d420d6ddcf05ba5d6e4d6a08c0e8776f6) contains a [standalone source](../paper/origin.tex) and its [three-page PDF](../output/pdf/origin.pdf). The [independent reading](origin-paper.md) covers the mathematical proof. The only new article concerns the conditional call criterion. No earlier paper or PDF was replaced.

The following comparison passed with Tectonic 0.17.0 and its package cache. The source archive contains only the TeX file. The bibliography is inline.

```sh
base=b32fe00d420d6ddcf05ba5d6e4d6a08c0e8776f6
out="$(mktemp -d /tmp/TLCA-7-origin.XXXXXXXX)"
git archive "$base" paper/origin.tex | tar -xf - -C "$out"
SOURCE_DATE_EPOCH=1797120000 tectonic --only-cached -Z deterministic-mode -o "$out" "$out/paper/origin.tex"
cmp "$out/origin.pdf" output/pdf/origin.pdf
shasum -a 256 "$out/origin.pdf"
pdfinfo -url "$out/origin.pdf"
```

SHA-256 `ef50f0d8010b46d2af55c0ac44c4a2e06f66c698026471588277ca318c67d34d`. The build gave no warnings. All three pages were rendered and inspected. Page 1 states the result and a worked example. Page 2 proves cancellation and both implications. Page 3 gives the test, the Lean scope and references. The paper uses A4, Latin Modern at 11 pt and 3 cm margins.

Ten of eleven link annotations target [the same revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/91c009e4f60b2dafb0c45f0896954dbdc4f656a4). The eight Lean links in order reach `cancel`, `forced`, `criterion`, `last_rank`, `double`, `yes`, `no` and `failure`. The other two reach [the head rules](../output/pdf/head.pdf) and [the earlier one-letter paper](../output/pdf/sole.pdf). The original question links to [Statman, page 1](https://tlca.di.unito.it/opltlca/problem7.pdf). [Issue 316](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/316) records the final GitHub checks.
