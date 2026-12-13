# From a binary table to the pair

13 December 2026 · [issue 251](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/251) · composition and source audit

## Integration check

Start with a supplied finite table, a starting state, and a tape whose two sides have finite support. The missing entry stops the run. The invariant at a block boundary encodes the scanned symbol and the two halves with nearest bit least significant. Appending outer blanks is immaterial. [Simulation.result](../formal/FrontierResearch/Minsky/Simulation.lean#L115) preserves the terminal data **before** cleanup. [halts](../formal/FrontierResearch/Minsky/Simulation.lean#L121) forgets the final state. [minsky](../formal/FrontierResearch/Minsky/Simulation.lean#L133) transfers the result to the book convention. A private loop between blocks would invalidate reflection. The [original review](../results/minsky-1967/README.md#independent-internal-review) checked both directions of the block proof.

1. For an arbitrary tape use [Universal.universal](../formal/FrontierResearch/Universal.lean#L39) on the compiled program at its encoded configuration. [PairTape.tape](../formal/FrontierResearch/PairTape.lean#L11) uses the same height as [Minsky.shared](../formal/FrontierResearch/Minsky/Words.lean), while W and H are the public [PairResult](../formal/FrontierResearch/PairResult.lean) definitions. Target and adjacent comparisons each go both ways. The stationary target and the bit invariant enter through [PairMachine](../formal/FrontierResearch/PairMachine.lean). Only the older three-letter theorem includes a forward weak path.
2. On unary input x, [numbers](../formal/FrontierResearch/PairTape.lean#L20) starts the recognizer with counters (2^x,0). Its initializer builds the x marks. This differs from the delimited convention in [Behavior](../formal/FrontierResearch/Minsky/Behavior.lean). The map f is computed within CM2. The second test uses W(f(x)+1). It does not assume that f commutes with successor.
3. A binary recognizer for either complement at every index would compile to the recognizer excluded by the corresponding conjunct of [PairResult.result](../formal/FrontierResearch/PairResult.lean#L52). The [positive and negative controls](../formal/FrontierResearch/PairTape.lean) use one and the same one-state table. The negative proof preserves the blank scanned cell and the empty right half at every finite step. No timeout is used.
4. [Minsky.graph](../formal/FrontierResearch/Minsky.lean) needs the given relation to be an equivalence and a table recognizing its paired graph. It supplies a reduction per such input to the earlier three-letter sequence. It asserts no enumeration theorem and no universality of the two-letter relation.

The [source note](../notes/2026-12-13-fixed-sources.md#checked-simulation-of-the-specified-table) gives the remaining classical identification of machine models, codings, and choice of a recognizer for a complete set. There is no input theorem assuming undecidability in the Lean simulation.

## Independent verdict

A separate Codex reader inspected 5f7b6a9 read-only against the source model. The reviewer found no blocking mathematical or formal objection. The review checked the first and second halting implications, the cleaned stationary endpoint, distinct parities at independent times on a non-halting input, the two non-erasing leaves, both input maps, the domain of the complement result and the contrasting controls. The reader also verified the distinction between the graph-recognizer theorem and a uniform theorem about external indices. The one qualification was to keep the identification of this binary tape model with general computability explicit. The revised papers and source note retain it.

This review did not run a second build. See [the combined verification](../results/sole-check.json) and [the original simulation record](../results/minsky-1967/README.md).
