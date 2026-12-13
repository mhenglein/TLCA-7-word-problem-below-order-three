# A Turing table on two counters

13 December 2026 · [Issue 235](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/235) · [Paper](../output/pdf/minsky-1967.pdf) · [LaTeX](../paper/minsky-1967.tex) · [Lean example](../results/minsky-1967/Example.lean)

**Result.** A finite deterministic binary Turing table gives one finite list of the four CM2 instructions. The list starts at address 0 on every tape. It halts exactly when the Turing machine halts. Its first counter then encodes the final tape and its second counter is zero. A second construction proves the result with the successor and subtraction convention in Minsky's Theorem 14.1-1.

[PairTape](../formal/FrontierResearch/PairTape.lean) now gives the fixed and consecutive **two-letter** comparisons for these machines, including positive and negative controls. The original three comparisons below concern the **three-letter** sequence. See [the composition](../research/claims/C084.md).

## Use the result

Import `FrontierResearch.Minsky` from the [standalone project](../formal/README.md). The basic interface needs only `FrontierResearch.Minsky.Simulation`. The following example takes an arbitrary table and tape.

```lean
import FrontierResearch.Minsky
open FrontierResearch Minsky

example {k : Nat} (T : TM k) (t : Tape) :
    ReductionSource.Terminates (program T) ⟨0,encode t,0⟩ ↔ T.Halts (T.start t) :=
  halts T t
```

For example, put one mark immediately right of a blank head. The input is (5,0). Moving right and keeping the blank puts the mark under the head. The result is (2,0). [The same program](../results/minsky-1967/Example.lean#L11) runs forever on a blank tape.

| Need | Lean entry point |
| --- | --- |
| Exact final counter configuration for any tape | [result](../formal/FrontierResearch/Minsky/Simulation.lean#L115) |
| Halting with address 0 in the original partial semantics | [halts](../formal/FrontierResearch/Minsky/Simulation.lean#L121) |
| A positive instruction path for each live step | [transition](../formal/FrontierResearch/Minsky/Simulation.lean#L65) |
| Reach the corresponding state and tape after any finite prefix, for either target | [prefixes](../formal/FrontierResearch/Minsky/Behavior.lean#L24) |
| The book's directed successor and zero jump | [minsky](../formal/FrontierResearch/Minsky/Simulation.lean#L133) |
| The input and output of §10.4 | [numerical](../formal/FrontierResearch/Minsky/Behavior.lean#L62) |
| Fixed literal target, weak reachability and consecutive words for one table | [fixed](../formal/FrontierResearch/Minsky/Words.lean#L21) |
| Fix even the word sequence before choosing the Turing machine | [shared](../formal/FrontierResearch/Minsky/Words.lean#L36) |
| A CM2 recognizer starting at (2^x,0) | [unary_iff](../formal/FrontierResearch/Minsky/Words.lean#L64) and [delimited_iff](../formal/FrontierResearch/Minsky/Words.lean#L70) |
| CM2-computable reductions on numbers | [tests](../formal/FrontierResearch/Minsky/Words.lean#L82) |
| One reduction for each recognized equivalence graph | [graph](../formal/FrontierResearch/Minsky.lean#L12) |

## Source conventions

[Marvin Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967, §§10.1](https://www.scss.tcd.ie/Martin.Emms/2062/PossReading/finite_and_infinite_machines_minsky.pdf#page=95) and [11.2](https://www.scss.tcd.ie/Martin.Emms/2062/PossReading/finite_and_infinite_machines_minsky.pdf#page=111) use two symbols. The state selects a program block. A scanned bit and two binary integers represent the tape. The nearest bit on each side is least significant. [Section 14.1, pp. 255-257](https://cba.mit.edu/events/03.11.ASE/docs/Minsky.pdf#page=3) explains how a pair of counters simulates several registers. We checked the printed pages in the MIT scan and the indexed text for the earlier sections. The MIT file had SHA-256 `7a6a20563b0e1054b84d2cd174721d94f0878964447840c87d093e4f8b123331`. No book scan is included here.

[The printed theorem on p. 257](https://cba.mit.edu/events/03.11.ASE/docs/Minsky.pdf#page=5) orders its exponents as the scanned bit a, left half m and right half n. The preceding paragraph orders the working registers differently. We use the theorem's order, consistently, at entry, between steps and at exit.

* **Book presentation.** [Book.step](../formal/FrontierResearch/Minsky/Book.lean#L16) uses the successor carrying an explicit next address allowed on p. 257. Subtraction falls through on success and branches unchanged on zero. We number from zero, enter at 1 and use a missing instruction to stop. We implement the theorem's behavior with our own blocks. We do not transcribe the earlier Table 11.1-1 with a next-only successor and explicit halt, or the figures instruction for instruction.
* **TLCA presentation.** [Dudenhefner, FSCD 2022, Definition 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf#page=3) and [ReductionSource.step](../formal/FrontierResearch/ReductionSource.lean#L8) increment and fall through. Subtraction falls through on zero and jumps on success. Halting means a failed lookup, including at the start. We compile directly to this language, then prove the conversion **from CM2 to the book convention** independently. The reverse route described in the [earlier source note](2026-12-13-fixed-sources.md) is unnecessary here.
* **Tape and control.** [TM k](../formal/FrontierResearch/Minsky/Tape.lean#L29) contains an initial member of `Fin k` and a vector of k rows. Each of the two entries per row either stops or specifies a bit to write, a left or right move and a next state. Both sides of the head have finite descriptions with infinitely many implicit blanks. There is no bound on their lengths. [recover](../formal/FrontierResearch/Minsky/Encoding.lean#L45) and [digit_bits](../formal/FrontierResearch/Minsky/Tape.lean#L71) recover every observable bit. Trailing blanks, an absolute head coordinate and the terminal state number are not part of the final register pair. At state boundaries the address still distinguishes the state.

## Proof route and checks

The initial plan on [the issue](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/235) was to compile a state block, prove positive paths, then strip them from a finite halting run. The construction also retains the final tape and implements the historical instruction convention.

1. **Layout.** [The size pass](../formal/FrontierResearch/Minsky/Layout.lean) computes disjoint consecutive blocks. Each starts with a test of register 0 followed by code for blank and ink. It measures both bodies before filling in any jump. The initial command jumps to the selected state even when that state is not first. `at_state`, `address_lt` and `address_injective` check actual code placement and addresses. No tape data enter this pass.
2. **Tape update.** Dispatch consumes the scanned bit. [Binary](../formal/FrontierResearch/Minsky/Binary.lean) counts pairs on the side being entered, using the remainder as the new bit. It doubles the other half and adds the written bit. [split_bits](../formal/FrontierResearch/Minsky/Tape.lean#L63) covers an empty side. The two directions exchange roles. A missing entry restores the consumed bit, so even an immediate stop on ink gives the correct output.
3. **Physical execution.** [Registers](../formal/FrontierResearch/Registers.lean) packs the virtual registers as prime powers. [Factors](../formal/FrontierResearch/Factors.lean) and [Assembler](../formal/FrontierResearch/Assembler.lean) implement the exact instruction paths. Division on a zero exponent restores the entire counter before branching. Scratch registers and B are zero at each boundary. [dispatch](../formal/FrontierResearch/Minsky/Simulation.lean#L39) selects the actual branch. [complete](../formal/FrontierResearch/Minsky/Simulation.lean#L77) reaches the first missing address with the tape intact.
4. **Reflection.** [Run.strip and simulate](../formal/FrontierResearch/Minsky/Trace.lean#L26) use determinism of a partial function. A run ending at a missing instruction must contain any prescribed prefix from the same start. Removing a live block strictly shortens the physical run. Strong induction therefore excludes spurious halts, even on a cycle. Initialization uses the same argument. This is a statement about termination and outputs. It does not assert that every visit to an internal address is a first return.
5. **Minsky's two counters.** [Book.live](../formal/FrontierResearch/Minsky/Book.lean#L102) puts instruction i at 3i+1. On a successful CM2 branch to q the book machine adds one to A and jumps to three times the clipped q. The instruction there subtracts that extra unit and falls through. This works even when the target is missing. [Book.result](../formal/FrontierResearch/Minsky/Book.lean#L146) proves exact stopping equivalence for arbitrary CM2 programs, including an empty program and arbitrary missing addresses.
6. **Numbers.** In [§10.4](https://www.scss.tcd.ie/Martin.Emms/2062/PossReading/finite_and_infinite_machines_minsky.pdf#page=101) the head starts on blank with x blanks before a single mark on the right. Its code is 5^(2^x). [classic](../formal/FrontierResearch/Minsky/Behavior.lean#L47) takes a table of quintuples, starts in state 0 and suppresses both entries of state 1 to stop on first entry. Output y means exactly y blanks before the first mark strictly to the right. [output_iff](../formal/FrontierResearch/Minsky/Encoding.lean#L55) verifies this by factoring the exponent of 5. A halt with no such mark has no numerical value. The CM2 input convention (2^x,0) has two checked initializers. One builds this delimited tape. The other builds x consecutive marks, giving right half 2^x − 1.
7. **Word comparisons.** [Drain](../formal/FrontierResearch/Drain.lean) clips jumps and the initial address before appending cleanup. [cleanup](../formal/FrontierResearch/Minsky/Words.lean#L11) proves termination equivalence and a common final state with both counters zero. [Compact.fixed](../formal/FrontierResearch/Compact.lean) at cap 240 gives all three comparisons at the same height. [Universal.universal](../formal/FrontierResearch/Universal.lean#L39) then handles the varying program as data. The simulation itself does not invoke this interpreter.

## Remaining scope

The table, program, tape map and word heights are explicit total Lean functions. The bounds are mathematical. Even small inputs can give impractically large integers and words. On the consecutive-marks convention, `tests` proves `Hardness.Computes` for each table's numerical height map. This includes a terminating CM2 implementation in the repository's input and output convention.

The proof uses no universal Turing machine or undecidability premise. An ordinary completeness argument must still supply a suitable Turing recognizer or universal machine, the coding of its inputs and the external computability results it uses. No theorem here converts arbitrary other machine models to this binary table or identifies all Lean functions with Turing-computable functions. The existing fixed CM2 interpreter is a separate checked result.

[The earlier universality note](2026-12-13-universal.md) distinguishes a canonical enumeration from one reduction per graph. Here `graph` takes an equivalence relation R and a table recognizing its paired graph on unary tapes. It supplies a total CM2 map g applied separately to x and y. There is no construction from arbitrary enumeration indices to such tables and no single proved CM2 algorithm on a pair (index, input). These results address the simulation dependency. They do not independently settle the entire TLCA question or modify the separate two-letter work.

## Related Lean work

We inspected [the four-to-two compiler](https://github.com/j49liu/matrix_mortality_lean/blob/aada88d44685f75d360fd2ca273563d97ab354d2/Mortality/SourceMachine/FourCounterToTwoCounter.lean) and [its pipeline](https://github.com/j49liu/matrix_mortality_lean/blob/aada88d44685f75d360fd2ca273563d97ab354d2/Mortality/SourceMachine/UniversalPipeline.lean). They start that transformation with four counters and use a different branch interface. [Lean-Wang's fixed Mathlib TM0](https://github.com/edemaine/lean-wang/blob/64268a3aaaef3eac65559352ef94f62ab9c00482/LeanWang/UniversalTM0/Semantic.lean#L400) connects a specific machine to partial-recursive codes. We neither imported nor replayed those projects. No priority claim follows.

See [verification and review](../results/minsky-1967/README.md) for the pinned proof, build, exact example outputs and independent reading. A next question is how to compile a standard index of graph enumerators into this explicit binary table with a checked input protocol.
