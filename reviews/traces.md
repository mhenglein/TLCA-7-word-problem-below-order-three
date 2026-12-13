# Lean review of the full head criterion

13 December 2026 · [issue 66](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/66) · [proof ba78cb1](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/ba78cb1eb283d5ba6b1d802df7147f1ce2f5b549/formal/FrontierResearch)

## Independent assessment

An independent AI reader checked the source quantifiers and the Lean declarations against [Statman](https://tlca.di.unito.it/opltlca/problem7.pdf), [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html) and the [draft argument](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/fa6051801d6a67872dedcb3905b258afa2167707/notes/2026-12-13-extensional.md). This reader was separate from the [blind reader of the paper](head-paper.md). The reader found no material encoding or proof gap within the stated scope.

- The closed syntax uses Shape, Body and Mix exactly as before, with proper atoms of arities one and two. The added W permits free variables for the stronger result. Any number of different binary atoms can occur as arguments. The restriction on bodies remains.
- Move steps only on the saturated head and retains extra arguments. Ready covers precisely the three forms in the proof. Probe shifts existing free indices before appending the new index zero. J uses a left and a right constructor for the two directions of the Step option.
- The reader accepted the restriction on opening because J.unprobe removes it. The substitution proof, the joint induction on the two preservation properties and the comparison by weight cover arbitrary βη paths via Church-Rosser. No normalization hypothesis is used.
- The reader checked the two negative controls and the inventory of allowed axioms. They stressed that Blocks quantifies over an arbitrary relation valued in Prop. An existence proof for such a relation does not give an effective certificate. The growing family witnesses a failure of literal search. It does not refute every possible algorithm.

The reader did not build the project. There was no dissent on the formal statement. The [ordinary review](extensional.md) raised additional presentation issues. The revised note and paper address those issues without changing Lean. In particular the lower bound for opening depth in the note is **outside** the verified statement.

## Integration and replay

I read back the actual constructors and signatures from Lean 4.33.1. [Head.J.sound](../formal/FrontierResearch/Head.lean), [Traces.open_iff and Traces.mixed_iff](../formal/FrontierResearch/Traces.lean) report exactly `propext` and `Quot.sound`. The rule rejecting a proposed proof from a given failure relation, `Blocks.excludes`, has no axiom dependencies. The converse in `blocked_iff` uses classical case distinction for the split rule. It reports `propext`, `Classical.choice` and `Quot.sound`. The two code-based negative controls have this same set. See the [complete per-theorem list](../formal/audit.json).

The [fresh checkout](../results/traces-check.json) of [f5ca2e0](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/f5ca2e0e9fe19aa8fbb83afc0495a7e3a105ccc9) includes the revised text and unchanged proof. The check reported `formal checks: PASS (v4.33.1; 64 audited declaration(s); kernel replay)`. All nine audited modules replayed. All 35 tooling tests and six experiment commands passed. I checked all 185 recorded hashes and compared the six outputs byte for byte with the committed results. The later review, registry and receipt edits leave the proof, commands, programs and paper intact.
