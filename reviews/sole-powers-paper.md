# Reconstruction of the nested request decision

14 December 2026 · [issue 397](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/397) · [draft](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/cb45dc46d66185f810f40746a34661d63b37e968/paper/powers.tex) · [revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/064ccd270e1c8e89e6a9480f9c2deb1fbae60d40/paper/powers.tex)

A fresh reader first identified [Statman's question](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html) as asking about the joint alphabet under βη conversion. The reader used the article before any notes, reviews or Lean. The paper concerns one restricted family. The [joint answer](../output/pdf/tlca7.pdf) is a different theorem.

## Initial objection

The reader declined to pass the nine-page draft. The scope and the limit of Lean were clear. The reader found no counterexample but requested more detail on the imported hypotheses, the mixed product with requests, finite projection when a rule is removed, the observation sequence and its tail, the finite list of contexts and the two final branch cases.

The integrator found a specific citation problem. Lemma 2 of the [copies article](../output/pdf/copies.pdf) states only the repeated-argument case. Page 12 now cites [the count argument for arbitrary lists](../notes/2026-12-14-sole-fresh-count.md) and [the exact Lean theorem](../formal/FrontierResearch/SolePrefix.lean#L148). The hypothesis is a nonempty list following y. The article uses [Theorem 7](../output/pdf/requests.pdf#page=9) for largest exponent at most one. The new proof for larger exponents uses the full transfer directly.

## Revision

Pages 2–3 give the cases and the substitution argument for any rigid term. Page 4 gives both directions on representatives, confluence and projection along an address. Pages 5–7 define the observation at an offset, justify eventual periodicity even for a request-bearing parameter and explain how removing a fresh rule isolates the target. Pages 8–9 separate the finite set from the induction on the length of an outstanding word of changes. Pages 10–11 count the positions forced by a changing parameter, then relate the final mismatch to the precise test performed by the next call.

The reader accepted the new definitions, dependencies and finite starting set. At the [twelve-page revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/064ccd270e1c8e89e6a9480f9c2deb1fbae60d40/paper/powers.tex) the reader still considered the result conditional. Three issues remained.

1. A parameter may contain requests at the same or a higher index. Pages 9–10 of the [next revision](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/7eef00cd9722a4a3303ca4213284281c9d0161e1/paper/powers.tex) prove the substitution property up to first entry. The formal hole represents the whole parameter during the lower-index induction. When it is opened the original exclusive bound is restored and the size is strictly smaller. This is a lexicographic induction, with a separate induction on the number of unentered changes.
2. The comparison with a fixed term might have a different starting position in its eventual cycle. Page 11 writes the equality of observations after the fixed offset. It needs only a rotation, since the argument checks a property at all positions or at arbitrarily late occurrences of one position.
3. Page 12 gives all three transitions of a displayed path. The branch has a common direction once both sides are following those paths. With two simultaneous starts excluded, the two states force alternating starts. Page 13 locates the disagreement in a finite test on that branch.

On the next read the reader accepted the combined induction, the rotation given a literal return to F₁, and the transitions given no simultaneous starts. The remaining objection was that two matching requests might take their parameters together repeatedly.

The conclusion of Lemma 6 concerns the **actual** infinite descent, including every parameter step. A simultaneous start forces a stop or a parameter step. The latter leaves the displayed paths on both sides, since each displayed path begins with R. Infinitely many such departures contradict Lemma 6 already on either single side. Page 12 first takes the later of the two cutoffs from Lemma 6, then excludes simultaneous starts. No well-foundedness of repeated simultaneous starts is assumed. Similarly the cycle on page 5 is a sequence of literal terms returning to F₁, so its right probes repeat as well.

**Final recheck.** The reader withdrew the simultaneous-start objection. On the common suffix the infinite assertion of Lemma 6 already applies to both actual descents. Every displayed path starts with R, whereas a simultaneous parameter step goes left. The reader also accepted the literal F₁ cycle, the shifted observations and the exhaustive transitions, and reported no remaining specific logical defect in the three repaired points. This is an internal mathematical review under the stated dependencies. The joint alphabet and the general single-letter question have different scopes from Theorem 1.

## Publication check

The [standalone source](../paper/powers.tex) follows the [deterministic build](../README.md#papers-and-build-instructions). Pages 1–8 rendered identically to those of the intermediate version. The integrator inspected all fourteen rendered pages and checked the eight external targets including three Lean anchors. Tectonic 0.17.0 ran with cached packages in one process with a 75 second limit. An empty directory supplied with only the LaTeX from the revised commit gave a byte-identical [PDF](../output/pdf/powers.pdf).

```
SHA-256 d128bc4eae010100df60b9568d1987c26325ab04bc5adb1ec9b7b955fa67087a
```

The product, cut and decision algorithm are ordinary mathematics. The formal result used is [C121](../research/claims/C121.md). [Issue 398](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/398) records public checks and handoff.
