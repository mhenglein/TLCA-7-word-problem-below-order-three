# Independent reconstruction of Appendix D

13 December 2026 · [issue 201](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/201) · internal read-only Codex review, recorded by the integrator

## Before reading any code

The reader started with [TLCA 7](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html). They then read only [the LaTeX at 57a970b](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/57a970bf058818a74ef2a1b614fe1d094d1d0814/paper/tlca7.tex). No earlier reviews, notes or Lean sources entered that reading. They confirmed the restriction to fixed binary letters using both variables, full conversion, independent orbit times, distinct stacks, the arithmetic compilation and the ordinary enumeration argument. They obtained d(2) = 12, d(5) = 16, d(13) = 19 and F(2) reducing to T with 23 prefixes. They recomputed the one-instruction trace from 17292 and 17293 to the common target 8648.

## Objections and changes

The reader judged the first Appendix D an outline. The [second version](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/057e984e3404a41ef98839d304855457a1f3c211/paper/tlca7.tex) addressed five objections.

1. The physical input is 2^x. Register zero already holds x as an exponent.
2. The initial five virtual values (2^x,0,0,e,1) give first physical counter 2^(2^x) · 7^e · 11. Cleanup reaches the missing address with both counters zero.
3. The text assigns all ten registers and explains copying, restoring, clearing and using the second physical counter.
4. The raw predicate R and selected predicate S have different input conventions. Enumeration on page 4 applies to all heights.
5. The code of the alleged negative recognizer is part of a finite program d. Supply the code of d to that program only after constructing it.

The reader rechecked the second version, including the two exponents 22 and 44 in h(0,0) and h(0,1) before the final base-two power. They requested two further clarifications. I made these changes in [4c43f8b](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/4c43f8b8ab534801fce1a842cd2ea4b7ae855019/paper/tlca7.tex).

* The reviewer suggested starting at one and counting even divisions. The actual [decoder](../formal/FrontierResearch/Decoder.lean) starts at zero and increments **before** dividing, including on the last odd number. Both give u+1. The paper follows the implementation. A zero cell never starts.
* An output y in register zero means physical counters (2^y,0). To run the interpreter on q, [initialization](../formal/FrontierResearch/PreludeCode.lean) exponentiates that virtual value again, writes the program code and sets the guard. The revised sentence makes the extra operation explicit.

The last two edits were checked by the integrator against the implementing definitions. No mathematical counterexample or disputed implication was reported. The [separate formal review](universal-formal.md) covers these declarations. The distinction between the internal two-counter results and the ordinary use of the Turing simulation remains material.
