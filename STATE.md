# Research state

**The mixed βη problem remains open here.** The [three-page note](output/pdf/unary.pdf) gives a decision procedure for all unary words, a known control. [C001](research/claims/C001.md) separates the formal common-reduct theorem from the general Church-Rosser result used in the paper.

- [Exact question](research/problem.md) and [source audit](sources/bibliography.md). The larger HOT language permits constants in bodies.
- [Lean definitions](formal/FrontierResearch/Lambda.lean) include all mixed inputs. K I is a weak normal form that still consumes an argument. The unary procedure cannot simply freeze such expressions.
- [Clean proof run](results/unary-check.json) at [2243878](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/224387892de893f0c1d108e8d7ad947c313a50e5) passed 35 tests, 16 exact axiom checks and kernel replay. No registered experiments ran.
- [Plan](research/PLAN.md) and [index](research/INDEX.md). The next structural question concerns the source of a partially applied binary head and which constants can be recovered from one input.

[Issue 2](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/2) tracks integration from 3c16b2f. See its latest comment for the integrated SHA and release of shared paths.
