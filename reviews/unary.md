# Independent checks of the unary theorem

13 December 2026. Two separate AI reviewers worked read-only. These are internal checks, not external peer review. [Proof snapshot](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/29a211d65c2539d85ed63dc2cb3a926c7684bd92) and [clean receipt](../results/unary-check.json).

## Definitions and proof

[Reviewer 3](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/3) compared the input grammar with the original and read the unary proof. The reviewer agreed with the mixed grammar and common-reduct result. They flagged that `unary_sound` only proves acceptance implies unrestricted conversion. The reverse implication for conversion uses general Church-Rosser outside Lean. This is now explicit in [C001](../research/claims/C001.md), the [paper](../paper/unary.tex) and the [verification instructions](../formal/README.md). The reviewer did not run builds. The integrator replayed the proof.

## Paper without Lean

[Reviewer 4](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/4) read the original and reconstructed the two passes before any Lean inspection. They flagged compressed recurrences, an omitted size argument, compatibility under contexts and the common-reduct step. They also stressed that A and I obstruct a weak comparison for mixed inputs. Their small informal test was not used as proof evidence.

The revision writes the homogeneous recurrence and the starred substitution explicitly, counts leaves and pairs, proves smaller trees of the same label stay fixed, lifts the redex argument through each parent and uses injectivity at the common endpoint. No Lean declaration changed. [The revised paper](../output/pdf/unary.pdf) was rendered with Tectonic and all three pages checked with Poppler. The four link annotations target the original and the Lean modules.

The fresh reader rechecked these revisions and found no substantive counterexample. They requested more explicit equations, the token size convention, exclusion of other labels and a reminder about bound renaming and η. The final text includes all five clarifications. The integrator checked the final edits and rendering.
