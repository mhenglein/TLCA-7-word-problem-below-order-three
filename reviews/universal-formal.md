# Independent review of the actual source machine

13 December 2026 · [issue 197](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/197) · internal read-only Codex review, recorded by the integrator

## Verdict

The reader found no defect in the [fixed interpreter](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/6aa5f3165009e2f2d8fc52be0c7a2223828ddea0/formal) or the [final shared implementation](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/9cf0964328ec29703057ae402d777dff5ff7d1c5/formal). Their review included the [earlier packed proof](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/fa1b1bffedd630d7928145f0f50af2b62ced88c7/formal) and the final two-file simplification. They flagged the distinction between the specified two-counter model and the external equivalence of machine models. They also flagged the restriction to marked inputs and the difference between raw heights and the heights selected by the pairing.

## What the reader checked

* [Dudenhefner, Definition 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf#page=3) matches the partial transition. A successful decrement jumps. Zero falls through. A missing address halts. Theorem 6 alone would give no hard fixed slice.
* Both branches of division return a clean scratch counter. A nonzero remainder restores the original first counter. A zero remainder returns its quotient. The one-step interpreter includes both increments and both cases of each decrement. When no instruction exists, the next guard test exits. Every live transition produces a positive path back to the marked entry, even on a self-jump. A finite terminating run strictly shortens along that path.
* In the diagonal proof the program d is built from the supposed complement recognizer and an input transformation. Only then is its code supplied as data. This avoids circularity. The final arithmetic computes the same expression after a constant, a copy or a decoded field is placed in register one.
* The reader independently transcribed the generated program, obtaining 22,163 instructions, with no explicit target past the first missing address and ten targeting it. They reported separate tests of increment, both decrement cases, missing addresses and a cycle. The integrator evaluated the actual Lean list and obtained the same counts and 4,041 explicit jumps.

To repeat the size check, run the following with `lake env lean --stdin` in formal after the build. These counts are a diagnostic. The equivalence is a theorem on every simulated program and configuration.

```lean
import FrontierResearch.Universal
open FrontierResearch Machine
def targets (p : List Instr) := p.filterMap fun i => match i with
  | .incA | .incB => none
  | .decA q | .decB q => some q
#eval let p := Universal.program
      let js := targets p
      (p.length, js.length, js.count p.length, js.filter (fun j => j > p.length) |>.length)
```

## Scope after review

[C071](../research/claims/C071.md) uses only the specified input marks for the universal machine. [C072](../research/claims/C072.md) proves lower bounds at raw heights. [C073](../research/claims/C073.md) proves an upper bound and both lower statements for all natural indices of the selected family. The three predicates share the same fixed letters. The formal files do not assert that CM2 recognition coincides with Turing recognition. The [ordinary argument](../notes/2026-12-13-fixed-sources.md) identifies exactly where that simulation is used. The subset and arity restrictions agree with [Statman's question](https://tlca.di.unito.it/opltlca/problem7.pdf).
