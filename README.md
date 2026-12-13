# TLCA 7. The word problem below order three

Can one algorithm decide βη equality of **all mixtures** of proper unary and binary combinators? The question remains open here.

[Original statement](https://tlca.di.unito.it/opltlca/problem7.pdf) · [Definitions](research/problem.md) · [State](STATE.md) · [Sources](sources/bibliography.md) · [Index](research/INDEX.md)

## A proof criterion for the full question

[Four proof rules for equality below order three](output/pdf/head.pdf) gives an exact test for a proposed finite proof. Compare the same variable, split applications, step at the head, or try both sides on a fresh variable when one atom lacks an argument. [Lean](formal/FrontierResearch/Traces.lean) proves that such a finite proof exists exactly when the original translations are βη-convertible. See [the rules](formal/FrontierResearch/Head.lean) and [the proof with an example of failure](notes/2026-12-13-extensional.md).

The search can run forever on unequal pairs. For example P x = x x x gives P P, then P P P, then P P P P and so on. Comparing with D D for D x = x x generates endlessly many different pairs. One invariant excludes them all. The missing step is to find effective proofs of failure for every unequal pair or prove that this is impossible.

## A limit on proofs of inequality

[Two closed words whose conversion classes no finite tree automaton can separate](output/pdf/counter.pdf) gives a fixed unequal pair of words on four proper binary letters. Every finite table gives the same state to some head reduct of the first word and some word reducing to the second. The table can depend on both inputs. This rules out three proposed representations of failure. See [the Lean proof](formal/FrontierResearch/CounterTables.lean), [paper review](reviews/counter-paper.md), [independent definition check](reviews/counter-formal.md) and [clean replay](results/counter-check.json).

## Partial results

For one nonerasing binary atom, [four states](notes/2026-12-13-mixed-sign.md) suffice to test whether a normal form exists. Two such atoms can defeat any fixed finite table. For [two products of reversal stacks](notes/2026-12-13-balance.md), an integer records the result instead. [Lean](formal/FrontierResearch/Balance.lean) proves that comparing these integers decides βη equality, including the divergent case.

The [four-page paper on the closed Barendregt numerals](output/pdf/numerals.pdf) gives a proof candidate that only zero and one can be represented by a word in the full alphabet. This would block the specific encoding in Statman's larger system. Other encodings remain possible. Lean verifies the [nonlinear case of the identity lemma](formal/FrontierResearch/Nonlinear.lean). The full numeral theorem remains a mathematical argument.

The [first argument comparison](notes/2026-12-13-closed-binders.md) permits every proper binary body when each binary leaf has its own first argument in the input. See the [finite tests including η](experiments/closed_binders/README.md). A [further argument](notes/2026-12-13-bare-k.md) allows K alongside these terms. There is no general procedure here for passing arbitrary binary heads as arguments.

The [square argument comparison](notes/2026-12-13-transform.md) covers another family alongside K and the closed abstraction terms. It includes both W x y = x y y and B x y = x (y y) y passed freely as data. See the [separate program and test limits](experiments/records/E006.md).

The [four-page paper and proof appendix](output/pdf/erasing.pdf) give a mathematical decision procedure for all unary atoms together with all binary atoms that ignore one argument. The procedure handles divergent inputs. See the [independent reading](reviews/eraser-paper.md) and [Python comparator](experiments/erasing/README.md). The finite tests cover examples. This extension has no Lean proof yet.

The [Lark argument](notes/2026-12-13-lark.md) proposes a comparison when L x y = x (y y) is also allowed anywhere. It tracks how often the next argument is applied to itself. The [reversal extension](notes/2026-12-13-flip.md) adds F x y = y x. The next argument can then become the operator. See the [executable comparison](experiments/flip/README.md). Both are ordinary proof candidates. Even this larger algorithm leaves out x y ↦ x y y. The [orbit lemma](notes/2026-12-13-orbits.md) and [synchronized version](notes/2026-12-13-sync.md) give separate tests for an undecidability approach.

## A checked control

[Read the three-page note](output/pdf/unary.pdf) on deciding the known unary case, including divergent words. The [Lean comparator](formal/FrontierResearch.lean) folds self-application. The [lambda proof](formal/FrontierResearch/Lambda.lean) verifies equivalence with having a common βη reduct. The [Church-Rosser proof](formal/FrontierResearch/ChurchRosser.lean) covers arbitrary conversion paths. Its theorem `unary_equal` proves the exact unary test in both directions.

The full mixed predicate is `FrontierResearch.Lambda.Equal`. For example, the binary rule A x y = x y and the unary identity I agree by η. Neither atom takes a weak step alone.

With Python 3.12 and Lean 4.33.1, run `python3.12 scripts/check_formal.py` for [standalone verification](formal/README.md). To reproduce from a clean commit run `python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-7-check-$(date +%s)`. Use a fresh output path. [Contributing](CONTRIBUTING.md) covers ownership and evidence.
