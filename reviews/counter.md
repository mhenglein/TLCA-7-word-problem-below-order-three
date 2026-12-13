# Independent attack on the fixed pair

13 December 2026 · [issue 155](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/155) · [c7ca5fe](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/c7ca5fe59f51c222f97d41110a49771ed7b6fc89)

The independent reader checked [the proof](../notes/2026-12-13-counter.md) against C019, C035, C041, Q002 and Q003. They found no mathematical repair necessary. In particular they checked the exact body and lack of further outputs in C041, cancellation, the off-diagonal reduction, the stationary orbit, the parenthesization of w and z, and the distinct βη normal forms. The collision uses literal iterates. The left head path goes forwards from the first input. The altered word goes forwards to the second input.

The reader accepted the regular nonseparability conclusion and both negative answers. The result leaves TLCA 7 open. The integrator additionally checked the analogous three-name question against the definitions of `Three.Blocks.first`, `Three.Blocks.excludes` and `Three.mixed_iff`. Section 5 was added after the first reading. The companion Lean proof is reviewed separately.
