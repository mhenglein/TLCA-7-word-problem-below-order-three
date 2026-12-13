# Independent checks of the two-counter statements

13 December 2026 · [issue 215](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/215) · internal review by two read-only Codex agents, summarized and checked by the integrator. [Paper-only reading](all-paper.md) and [multiplicity review](multiplicity.md) are separate.

## Every height

The first reviewer read [6212536](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/621253653979de27e3c79277b5a1ef3f0db8989a) without earlier reviews. The grammar admits all proper unary and binary bodies. [Traces.mixed_iff](../formal/FrontierResearch/Traces.lean) connects the finite criterion to full βη. [DataOrbit.word_iff](../formal/FrontierResearch/DataOrbit.lean) compares the two times independently. Its forward result identifies directed paths to a high stationary target only. [Raw.paired](../formal/FrontierResearch/Raw.lean) proves recognition of the paired graph. It alone says nothing about hardness of that graph.

Checks included the low-code path 0 → 51 → 3 → 3, distinct codes 0 and 1, zero table digits, both directions of subtraction in the tall T calculation and independent times. The successor orbits of 0 and 2 meet at times 2 and 0. They never agree at equal times. In Raw.scan, each failure consumes positive physical time. If every trial fails, assuming a finite execution yields a strictly shorter residual execution after each trial. This excludes a false halt. A witness at time pair zero is tried.

The reviewer **withheld release** at the component revision. The module was missing from the audit and registry, and the default Lake build checked too little. The integrator added every new module to both inventories, generated the index and ran the full clean gate. The reviewer confirmed the receipt and the separate kernel log at [2bce36f](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/2bce36fa819ad16d46757223650ff83f5b36a5bb). The remaining stale descriptions of the upper bound were corrected in [README](../README.md) and [STATE](../STATE.md). The infrastructure-only subcheck says NOT_RUN for Lean by design. Use the outer [receipt](../results/all-check.json) for the formal result.

## The same letters and the same input map

The second reviewer read [4661322](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/46613225186e01f95f0448749ad317723fec064a), [e47f5a7](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/e47f5a7f764f21edc031dc7481f5bdffb656ada3) and the [joint result](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/429687a66383fd60bd8bc5a8b35bd0c08a6859e3) against [Statman](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html).

* A first hit of address zero is forced by the temporary increment and decrement cycle. The two versions agree through the hit. For the skip command the real path visits addresses 0, 1, 2, 3, 0.
* A meeting in an internal state gives a common future mark. Marks are injective in the datum for each fixed program. Totality is needed for those arbitrarily late visits. The identity separates 0 from 1 and the constant-zero function merges them.
* An empty program needs a positive budget to observe a missing address. The increment and successful decrement cycle never accepts. A candidate y recurs with arbitrarily large budget. A smaller member contradicts stability. The compiled stage returns the next encoded pair, with zero physical scratch.
* A normalized exit from the returning prefix would be stuck forever. Thus [Combined.preserve](../formal/FrontierResearch/Combined.lean) protects each step before and after appending the second entry and redirecting jumps. Address zero carries the stage program. The halting input adds twice the prefix length, including in the diagonal. Both use the cleaned joint list.
* [CeerUniversal.together](../formal/FrontierResearch/CeerUniversal.lean) allows only the three non-erasing binary bodies. Unfolding the input and seed shows all three occur. It supplies one total reduction per recognized equivalence relation. The same map acts on both inputs. The reviewer rejected inferring a uniform map on canonical indices just from the component theorems. [C068](../research/claims/C068.md) is a separate ordinary construction.

After review the only change to the 13 modules was a helper rename and its one use in FirstReturn to satisfy the audit name check. The integrator checked the diff against the reviewed proof. The [final replay](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/9448f59915dd579b73e05c0bc29e8bd491ef02ef) includes both that change and the two additional modules in the multiplicity review. No alternative axiom or external machine assumption is present in the new theorems. Identifying this machine model with ordinary Turing computation remains [external](../notes/2026-12-13-fixed-sources.md).

## Size check

After building the audited modules, use `lake env lean --stdin` in `formal` on the following input.

```lean
import FrontierResearch.CeerUniversal
open FrontierResearch
#eval (UniversalOrbit.machine.length, (Combined.joint UniversalOrbit.machine).length,
       Machine.base (Drain.clean (Combined.joint UniversalOrbit.machine)))
#check CeerUniversal.together
#print axioms CeerUniversal.together
```

The measured triple was (22287, 44450, 279936). The entry offset is 44574 and the cleaned length 44452. The target height is 403476680. This is a finite construction with exceptionally large terms. These figures check the indexing convention. They play no part in the proof.
