# One sequence representing every enumerable equivalence relation

13 December 2026 · [A077](../research/approaches/A077.md) · [A080](../research/approaches/A080.md)

A computably enumerable equivalence relation, or ceer, is an equivalence relation on the natural numbers with enumerable positive pairs. A universal ceer can represent each such relation by applying one computable function to each **individual** input. This requires more than encoding a joint yes/no question about two inputs.

**Claim.** One can choose the fixed letters in the [paper](../output/pdf/three.pdf) so that their sequence W also has the following property. There is one total computable function F such that for every canonical ceer index e and all x,y,

    x Rₑ y   iff   W(F(e,x)) ≡βη W(F(e,y)).

The representation transfers classical orbit ideas to this restricted family of proper binary combinators. [Gao and Gerdes, Definitions 1.1–1.3 and §2](https://invariant.org/papers/ceer.pdf#page=3) give the canonical enumeration and the universal relation. Definition 2.1 credits the iteration formulation to Ershov. Their Theorem 2.2 relates indices for equivalence closures and partial maps. The construction here uses a total stage routine on an enlarged state, and explicitly checks what happens between returns.

## Keep the least element seen so far

For a fixed standard enumeration of machines that output pairs, run machine e for t steps. At stage zero take no edges. Join endpoints of the pairs seen by stage t in an undirected graph. Let E(t) be connectivity, including the empty path. Its classes are finite, since only finitely many points are incident to edges. Their union as relations over all stages is Rₑ. Every path is finite, so it appears by some finite stage. Every ceer arises this way by choosing a machine that enumerates its positive pairs.

Let L(t,x) be the least element of the component of x. Compute it from the finite graph. Taking the minimum among only direct neighbours fails on the path 2–3–1. Both 2 and 1 can then remain fixed despite being connected.

There are two identities.

    L(t,x) = L(t,y)   iff   x E(t) y.
    L(t+1,L(t,x)) = L(t+1,x).

For the first, values in the same component have the same minimum, and equal minima supply a common point. For the second, x and its previous minimum are still connected. Thus the routine can forget the original x. At stage t it holds the canonical state (e,t,L(t,x)). Starting at (e,0,x), it increments t and recomputes the new minimum from the current value.

## Implement a genuine return state

Use a single deterministic Turing routine for the bounded simulation and finite graph traversal. Encode each triple canonically, for instance by three unary blocks with separators and end markers. Reserve a control state solely for entry. At exit replace the tape by the new triple, erase work and any old data, move the head to the first marker, and enter that state again. This can be done by keeping boundary markers for all visited cells, writing a fresh copy of the result, and sweeping the old workspace. Use a left boundary at the original origin. Every round takes finitely many steps, including when the simulated enumerator has already stopped or enumerates nothing.

It matters that the compiler preserves this interface. Equivalence of halting sets alone would be insufficient. Use the block constructions in [Minsky, §§11.2 and 14.1](https://www.scss.tcd.ie/Martin.Emms/2062/PossReading/finite_and_infinite_machines_minsky.pdf#page=138). At a simulated Turing control state the two tape halves and scanned symbol are the data. Use a tape alphabet with blank digit zero. Two base-b stacks with nearest digit least significant give the same registers for exactly the same finite tape relative to the head. A move uses multiplication and addition to push and quotient with finite remainder to pop. Implement multiplication by a fixed constant by moving each unit into that many units of a zero scratch register, then moving the result back. Division removes groups of the constant size, counts full groups in scratch, stores the remainder in finite control and moves the quotient back. Scratch is zero at the next block boundary. The entry marker is fixed, so one block start suffices for the checkpoint.

Encode the finite bank of registers by exponents of distinct primes in one physical counter. The second is zero at boundaries. A virtual increment multiplies by its prime. A virtual conditional decrement divides into the other counter, keeping the remainder in control. On zero remainder transfer the quotient back. Otherwise restore the product by multiplication and adding back the remainder. This implements the zero branch without changing the data. Give each block private internal addresses and use the [CM2 branch translation](2026-12-13-fixed-sources.md). All transitions out of an entry block execute at least one instruction. Only a return to the simulated entry state can revisit the designated address. Thus for fixed e the entry mark determines both t and the current value, with a computable canonical encoding.

## Why internal work cannot produce false matches

If x Rₑ y, choose a stage t witnessing connectivity. Round t takes a checkpoint at stage t to one at stage t+1. Connectivity persists, so both trajectories visit the same checkpoint at stage t+1, even if t = 0. Their instruction counts may differ.

Conversely suppose that two runs meet **anywhere**, including inside the graph traversal, division or data cleanup. Follow their identical future until a checkpoint of the first run. Such a checkpoint exists because each round terminates. The second run is now at its own checkpoint at that address. Injectivity gives equality of both stages and both minima. The first identity gives x Rₑ y.

[Checkpoint.transfer](../formal/FrontierResearch/Checkpoint.lean) verifies this proof from an explicit local first-return contract. Its `clean` lemma excludes every unaccounted visit. The three-instruction `tick_returns` control realizes that contract for equality. The general compiler argument above remains ordinary mathematics.

## Using the same three letters

Place the nonhalting checkpoint program first and the universal halting recognizer of the paper after it. Shift every recognizer address and jump by the first program's length. On the intended checkpoint inputs no old run falls through or jumps out, since all rounds return. On the recognizer inputs the translated control stays in the second part until it exits. Use separate starting addresses. Clip the resulting program's exits and add the two cleanup loops exactly once as in [Drain](../formal/FrontierResearch/Drain.lean). No successful checkpoint path changes. Denote this final list by d.

Take the table of d. The table, the third letter and W are independent of the input and the choice of entry. For F(e,x), take the bit-zero height at the checkpoint start (e,0,x), using the compiler limit as the cap. This is the height in [Meeting.call](../formal/FrontierResearch/Meeting.lean). The halting entry may independently use the smaller cap 240 as in [Compact.fixed](../formal/FrontierResearch/Compact.lean). The cap changes only the encoding of inputs. It never changes the table or any word at a given index.

[Meeting.meet_iff](../formal/FrontierResearch/Meeting.lean) proves that conversion of the two calls is exactly intersection of the two machine runs. It recovers both counters by parity and cancellation, with no assumption on the two arrival times. This proves the displayed claim. Equality on all indices is itself enumerable by [Enumerate.equal_iff](../formal/FrontierResearch/Enumerate.lean). Hence the very same sequence gives a universal ceer and both complete unary tests.

The mathematical construction is effective but may give very large words. No minimal alphabet or priority assertion follows.

## A smaller stage proof inside CM2

[Appendix F](../output/pdf/three.pdf#page=10) gives a second construction from a graph recognizer. The graph is already assumed to be an equivalence relation, so testing one candidate at a time suffices. At stage t try the exponent of two in t+1. Give the recognizer t instruction lookups on the current value and candidate. On success keep the smaller of the two. This tries each candidate at arbitrarily late stages. An orbit stays in its class and cannot drop forever. If its final value were not least, a sufficiently late test would lower it. Thus related inputs share a late mark, and any meeting implies relatedness.

The word sequence is fixed by one returning interpreter followed by a halting interpreter. Every run for a total function returns to the address zero mark for the next value before visiting zero again. The argument in [FirstReturn](../formal/FrontierResearch/FirstReturn.lean) temporarily changes the instruction at zero so that every subsequent visit there has the same counters. The first such visit already has the prescribed output. Restoring the instruction at zero cannot change a run from the command entry through that first visit. Determinism now moves a meeting between visits to a meeting at a mark.

[CeerUniversal.together](../formal/FrontierResearch/CeerUniversal.lean) gives an equivalence relation recognized on all paired heights and a total CM2 reduction for each CM2-recognized equivalence relation. It simultaneously proves completeness of the three unary tests in the same model. Its formal quantifiers are ∀R ∃g. The theorem at the top of this note gives ∃F ∀e by a separate ordinary construction. Both agree on individual-input reducibility. [Model boundary](2026-12-13-fixed-sources.md#direct-proof-in-one-computation-model).
