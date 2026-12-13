# Independent check of the stronger reduction

13 December 2026 · [Issue 183](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/183) · internal Codex review · integrator's record of the report

## Scope and readback

A separate reader compared [TLCA 7](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html) with the definitions. They confirmed the arity convention, the combined alphabet and full βη conversion. Conversion permits arbitrary intermediate lambda terms, including open ones. The restricted input syntax does not constrain intermediate conversions.

The reader checked [Fixed](../formal/FrontierResearch/Fixed.lean), [Drain](../formal/FrontierResearch/Drain.lean), [Representation](../formal/FrontierResearch/Representation.lean) and [ReductionOrbit](../formal/FrontierResearch/ReductionOrbit.lean) in both directions. The partial source machine has unbounded jump targets. Clipping belongs to the simulation. Neither the reduction nor the representation requires the two orbit times to agree. The reader also checked how bit-zero encodings recover configurations and how [Checkpoint](../formal/FrontierResearch/Checkpoint.lean) handles a meeting inside a routine.

The reader reported a clean replay with Lean 4.33.1 at [eca798d](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/eca798db9367d1932e03a7f260e2113c0e609c9f), with 659 audited declarations including Compact.fixed and the height control. They separately built [the enumerator](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/e3f35cc43eed9a0079532c4ccd5d800def1aabd8). The integrator checked that only that module and the two audit files changed under formal between eca798d and [the 673-declaration replay](../results/fixed-check.json). The finite search is sound by induction on depth. Eventual success takes the larger of the two bounds at a split. A failed finite test supplies no negative conclusion.

## Objections and limits

The reader flagged an offset between a witnessed edge and a shared return, and a missing source link in the draft. The [revised note](../notes/2026-12-13-universal.md) uses an empty graph at stage zero. Round t computes the label at stage t+1. A connection visible by stage t certainly gives a shared return at stage t+1. This uses monotonicity and also covers t = 0. The [source note](../notes/2026-12-13-fixed-sources.md) now supplies the linked CM2 translation.

The reader identified two external ingredients. The earlier proof uses Dudenhefner's source undecidability theorem. The fixed-alphabet proof uses a fixed universal recognizer and its compiler. No formal declaration assumes either as an axiom. The notes give the ordinary mathematical construction. The review verifies the formal transfer under its stated hypotheses. It does not certify the compiler in Lean.

For the independent paper reading see [the reconstruction](fixed-paper.md). No disagreement remains about the reduction itself.
