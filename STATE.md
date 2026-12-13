# Research state

**The mixed βη problem remains open here.** The [three-page note](output/pdf/unary.pdf) gives a decision procedure for all unary words, a known control. [C001](research/claims/C001.md) separates the formal common-reduct theorem from the general Church-Rosser result used in the paper.

- [Exact question](research/problem.md) and [source audit](sources/bibliography.md). The larger HOT language permits constants in bodies.
- [Lean definitions](formal/FrontierResearch/Lambda.lean) include all mixed inputs. K I is a weak normal form that still consumes an argument. The unary procedure cannot simply freeze such expressions.
- [Clean proof run](results/unary-check.json) at [2243878](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/224387892de893f0c1d108e8d7ad947c313a50e5) passed 35 tests, 16 exact axiom checks and kernel replay. No registered experiments ran.
- [Plan](research/PLAN.md) and [index](research/INDEX.md). The next structural question concerns the source of a partially applied binary head and which constants can be recovered from one input.

[Issue 2](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/2) tracks integration from 3c16b2f. See its latest comment for the integrated SHA and release of shared paths.

## Mixed weak reductions

[C002](research/claims/C002.md) proves a terminal atom restriction for arbitrary mixtures, including erasure and duplication. [Clean replay](results/origins-check.json) of fe02425 passed all 22 named audits. This restricts weak extraction of constants. The full βη problem remains open. [Issue 5](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/5) records integration and ownership. [Issue 7](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/7) tests a βη version for projections.

## One generator

[C003](research/claims/C003.md) gives a mathematical argument excluding the simultaneous extraction of K and I from a single word by application, up to βη. The new argument is outside Lean. It leaves multi-input reductions open. [Issue 7](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/7) tracks review and release of paths.

## Constant functions

[C004](research/claims/C004.md) gives a mathematical comparison for the union of all unary heads, K and binary heads ignoring their first argument. It uses finite tables and ground equations. The Lean comparator remains unary. [Issue 9](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/9) tracks integration. The next case is [other erasing heads](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/11).
