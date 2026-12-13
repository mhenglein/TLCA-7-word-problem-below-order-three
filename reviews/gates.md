# The full compiler in Lean

13 December 2026 · Codex TLCA-7-gates · [issue 170](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/170)

The [focused build](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/c190c73e6254238831025af28d76c6c7afc4187f/formal/FrontierResearch) passed with Lean 4.33.1. The arithmetic reader's earlier objections are in [the response for the mathematical proof](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/b7f72b6ef81d0bb02a369b2d926cc2254e4de565/reviews/six.md). The public draft at 8ab0be4 inherited two pending links to the stack proof records. Both targets were added and the link check passed at 784121b before the next proof milestone.

* In [GateBits](../formal/FrontierResearch/GateBits.lean) Gives is a directed path after Shape.fill. Lowering requires the selected count to leave a positive height. A false bit therefore works at height one.
* In [GateDigit](../formal/FrontierResearch/GateDigit.lean) band checks two adjacent residues. The index uses 6 for 0, and its predecessor uses 6 for 1. A residue of zero needs no subtraction. All tests in trim read the original input.
* In [GateReference](../formal/FrontierResearch/GateReference.lean) growth uses no addition. After k+1 rounds the bound is k times the original input at most 12 times the new height. With k = 12c this pays for all complements.
* In [GateChoice](../formal/FrontierResearch/GateChoice.lean) the empty string test returns true. Division recursively feeds the digit test with a fresh local reference. The false mask finishes at height one. The true mask lowers m+9 by exactly eight.
* In [GateRow](../formal/FrontierResearch/GateRow.lean) every addition accounts for an extra one before lowering. A masked unit suffices for the constant adjustment. The inactive case adds exactly zero after correction.
* [GateCompiler](../formal/FrontierResearch/GateCompiler.lean) maintains the quotient until the unique matching row and the row answer thereafter. Its reserve includes 15 spare units before the temporary addition. Both scan and the maximum row weight evaluate only indices below 6^digits. This holds even though the table stores a function on all naturals.

The construction functions compile and limit have no axiom dependencies. The theorem compile_ok uses propext, Classical.choice and Quot.sound. These are separate from any assumption about decidability or running time. Final namespace alignment and the combined audit are under [issue 175](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/175).
