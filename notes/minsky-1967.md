# A Turing machine with two counters

13 December 2026. [Issue 235](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/235). Base `ec315f58d8c40ca24bfc0fbc292889b5f97d6807`.

## Question and proof plan

Given a finite table of binary Turing instructions, compile it once. For every state and every finite tape on a blank background, keep the address independent of the tape. Start the counters at (2^a 3^m 5^n, 0), where a is the scanned bit and m and n encode the two sides nearest bit first. Test termination in both directions and retain the final tape before cleanup.

1. Use a two-sided list tape, separate from its arithmetic representation. Read blank beyond either end. Write, move one cell and change state. A missing transition stops.
2. Compile a block for each state. Divide by two to dispatch on the scanned bit. Push the written bit on one side and pop the other side. Clear scratch, or restore the scanned bit on halt. Calculate addresses in a separate size pass.
3. Use the existing assembler to realize each transition by a nonempty path of actual instructions. Strip these paths from a terminating physical run to prove reflection, including cycles. Check the original branch convention separately.
4. Instantiate Drain and Compact.fixed. Prepare unary inputs for the repository's numerical recognizers and test concrete halts and loops.
5. Check declarations, replay the kernel, compare the primary sources, obtain independent review and record the remaining assumptions.
