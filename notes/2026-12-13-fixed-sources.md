# From a universal machine to the fixed comparisons

13 December 2026 · [A079](../research/approaches/A079.md)

## What the source must supply

[Statman, TLCA 7, p. 1](https://tlca.di.unito.it/opltlca/problem7.pdf) and [RTA 96](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/96.html) ask for equality of the lambda translations with order counted by arguments. Arbitrarily large finite bodies are allowed. Both inputs may be built using a common fixed subset. The implication from a hard subset to a negative answer uses only inclusion.

[The earlier answer](../research/claims/C064.md) used [Dudenhefner, FSCD 2022, Definition 2 and Theorem 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf#page=3). That theorem concerns a pair consisting of a machine and a starting configuration. A jointly undecidable relation need not have an undecidable fixed slice. For example the relation “e halts and n is zero” has only empty or singleton slices when e is fixed.

## One fixed source

Let K consist of the codes of pairs (machine, input) that halt. Simulation enumerates positive answers. Each computably enumerable set has a recognizer, so pairing that recognizer with an input reduces membership to K. If there were a decider for K, run it on a program and its own code and halt precisely when the answer is negative. Applying this new program to its own code contradicts the answer in either case.

Fix a machine recognizing K. [Minsky, 1967, Theorem 14.1-1, p. 257](https://www.scss.tcd.ie/Martin.Emms/2062/PossReading/finite_and_infinite_machines_minsky.pdf#page=138) simulates a given Turing machine with one program on two registers. See the [book record](https://books.google.com/books/about/Computation_Finite_and_Infinite_Machines.html?id=M_I90AEACAAJ), §§11.1–11.2 and 14.1. The tape data determine the prime exponents of one input register and the other starts at zero. The initial address and program are independent of the tape. The input encoding may be very expensive but is effective. The universal machine is fixed **before** invoking this construction.

The branch translation immediately before [Dudenhefner's Theorem 6, p. 16:4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol228-fscd2022/LIPIcs.FSCD.2022.16/LIPIcs.FSCD.2022.16.pdf#page=4) uses the following block starting at address p. Addresses refer to the expanded blocks.

    dec c (p+3)
    inc c
    dec c q

On success the first instruction decrements c and jumps to the next block. On zero it falls through, increments to one and then decrements to zero while jumping to q. A bare jump uses just the last two instructions. Any explicit halt goes to the old first missing address. This is effective and keeps the program finite. It neither uses reversibility nor changes either counter on the zero branch.

Use the final program as input to [Compact.fixed](../formal/FrontierResearch/Compact.lean). The clipping and cleanup construction is verified by [Drain](../formal/FrontierResearch/Drain.lean). Only the input height depends on the encoded tape. This gives the same computable map reducing K to the fixed-target and adjacent equality sets. No assertion that arbitrary words admit this representation is needed.

[Enumerate.equal_iff](../formal/FrontierResearch/Enumerate.lean) checks a total positive-witness predicate for all words, including unpromised low indices. It need not stop searching on negative instances. The proof of completeness in the computability sense uses the mathematical interpretation of these finite constructions as algorithms. The Lean declarations do not import a theorem stating the undecidability of K or compile a universal Turing machine.

## Provenance and limits

Rechecked TLCA 7, RTA 96, the FSCD paper and the indexed Minsky scan on 13 December 2026. The scan is a third-party teaching copy. The web index returned the theorem text on printed p. 257. A subsequent direct download attempt did not resolve the host. The links include the book metadata and page number so the argument does not depend on that one URL. No copy of the book is redistributed.

Searches combined Statman, TLCA 7, RTA 96, proper binary combinators, order two, fixed alphabet, lambda word problem, universal ceers, two-counter machine and Lean. [OpenTCS](https://opentcs.cc/problems/the-word-problem-below-order-three/) explicitly relies on a historical TLCA snapshot and is unreliable on the meaning of order. The original controls the interpretation. The [CM2 Coq library](../sources/bibliography.md#the-source-problem-and-arithmetic-precedents) concerns the source problem. The [two-counter pipeline in the Lean matrix mortality project](https://github.com/j49liu/matrix_mortality_lean/blob/aada88d44685f75d360fd2ca273563d97ab354d2/Mortality/SourceMachine/UniversalPipeline.lean) at the checked revision uses another simulation interface. It was inspected as related work, neither replayed nor imported. These checks did not identify a previous fixed-alphabet proof for the exact TLCA restriction. The search is incomplete and establishes no priority.

## Direct proof in one computation model

The [physical interpreter](../formal/FrontierResearch/Universal.lean) now provides another route to the lower bound. Fix the four instructions of Definition 2. Recognition uses initial address zero and counters (2^x,0). The [height transformations](../formal/FrontierResearch/Hardness.lean) are proved computable in that same model. Even a recognizer of negative instances leads to an internal contradiction. The [packed theorem](../formal/FrontierResearch/Packed.lean) includes a positive recognizer for the selected inputs. Neither argument calls an external theorem about Turing machines.

To use the convention (2^x,0) for a Turing input x, begin with x in the first virtual register and all other virtual registers zero. Transfer each of those x units into one further tape digit by a fixed-base push, multiplying by the base and adding the nonblank digit. Transfer or reverse the resulting stack to the correct side, supply the start marker and leave the scratch registers empty. This prepares a unary tape. Each push and transfer is a finite register routine. The register simulation of Minsky §§11.2 and 14.1, with the branch conversion above, then recognizes any given computably enumerable set. Conversely a Turing machine can implement the finite instruction lookup and arithmetic on two natural counters. This last change of model is ordinary mathematics. It is outside the CM2 declarations.

The upper bound for all heights in [C066](../research/claims/C066.md) uses enumerable conversion proofs. [C074](../research/claims/C074.md) now implements a different search in the same two-counter model. Its input n need not be a code for a machine state. [C076](../research/claims/C076.md) adds a universal equivalence graph and preserves the tests using one joint program. It fixes that program before choosing a graph recognizer.

For this last result one only needs the Turing-to-CM2 translation on **recognizers**, including recognizers of graphs on the numerical code 2^x(2y+1)−1. Translate each graph recognizer by the unary tape initialization above. Lean constructs a total CM2 reduction. An ordinary Turing machine can simulate the reduction until its specified exit and recover y from the power 2^y by repeated division. Thus the ordinary result uses no unproved output property of a Turing simulator. The [earlier uniform indexing argument](2026-12-13-universal.md) separately gives one computable function of a canonical index and an input.

## The same interpreter for the pair

13 December 2026 · [C081](../research/claims/C081.md) and [C082](../research/claims/C082.md)

Fix the program p for K obtained above by Minsky's simulation and instruction translation. For an input x let c(x) be the resulting starting configuration, including any initial register encoding. Use [Universal.universal](../formal/FrontierResearch/Universal.lean#L39) with p and c(x). The configuration s(x) = startAt 0 p c(x) is an effective finite encoding. The same fixed list Universal.program now halts from s(x) exactly for x in K.

Take n(x) = PairMachine.startCode Universal.program s(x). This is a total computable map by the explicit products, powers and address calculation. [PairResult.verified](../formal/FrontierResearch/PairResult.lean#L28) supplies the circuit for this one program. Apply [target_iff](../formal/FrontierResearch/PairMachine.lean#L27) and [adjacent_iff](../formal/FrontierResearch/PairMachine.lean#L51) to s(x). Thus x belongs to K exactly when W(n(x)) equals the fixed W(H), and exactly when W(n(x)) equals W(n(x)+1). A decision procedure on this pair would decide K. The finite certificate test described above supplies the upper bound even at small heights.

This uses the arbitrary starting configuration theorem. It does not require a tape representation with input register exactly 2^x. [PairResult.reduction](../formal/FrontierResearch/PairResult.lean#L36) uses that special register input for a separate machine-level proof. The simulation of Turing machines, the ordinary computability of the finite encodings and the starting completeness of K are mathematical inputs to the ordinary conclusion.

## Checked simulation of the specified table

The preceding account gives the historical route. [C083](../research/claims/C083.md) now proves the simulation of a supplied deterministic binary table for any finite tape with blank padding. [C084](../research/claims/C084.md) uses the public W and H to prove both tests at one height. The tape theorem takes the table and tape directly. On a unary input of x marks the numerical theorem proves computability of the common index function in CM2. The second height is its successor.

Thus the formal lower bound and the exclusion of binary table recognizers of the complements use no external simulation theorem. An ordinary statement about *every* computably enumerable set still uses the identification of classical recognizers with this tape convention and the effectiveness of ordinary encodings. The classical K argument starts with its recognizer. A graph recognizer likewise gives one reduction per supplied equivalence relation. Uniform coding from other enumeration systems is outside these declarations.
