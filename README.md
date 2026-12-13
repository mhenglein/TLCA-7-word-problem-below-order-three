# TLCA 7. The word problem below order three

Can one algorithm decide βη equality of **all mixtures** of proper unary and binary combinators? The question remains open here.

[Original statement](https://tlca.di.unito.it/opltlca/problem7.pdf) · [Definitions](research/problem.md) · [State](STATE.md) · [Sources](sources/bibliography.md) · [Index](research/INDEX.md)

## Partial results

The [four-page paper on the closed Barendregt numerals](output/pdf/numerals.pdf) gives a proof candidate that only zero and one can be represented by a word in the full alphabet. This would block the specific encoding in Statman's larger system. Other encodings remain possible. Lean verifies the [nonlinear case of the identity lemma](formal/FrontierResearch/Nonlinear.lean). The full numeral theorem remains a mathematical argument.

The [first argument comparison](notes/2026-12-13-closed-binders.md) permits every proper binary body when each binary leaf has its own first argument in the input. See the [finite tests including η](experiments/closed_binders/README.md). A [further argument](notes/2026-12-13-bare-k.md) allows K alongside these terms. There is no general procedure here for passing arbitrary binary heads as arguments.

The [four-page paper and proof appendix](output/pdf/erasing.pdf) give a mathematical decision procedure for all unary atoms together with all binary atoms that ignore one argument. The procedure handles divergent inputs. See the [independent reading](reviews/eraser-paper.md) and [Python comparator](experiments/erasing/README.md). The finite tests cover examples. This extension has no Lean proof yet.

The [Lark argument](notes/2026-12-13-lark.md) proposes a comparison when L x y = x (y y) is also allowed anywhere. It tracks how often the next argument is applied to itself. The [reversal extension](notes/2026-12-13-flip.md) adds F x y = y x. The next argument can then become the operator. See the [executable comparison](experiments/flip/README.md). Both are ordinary proof candidates. Even this larger algorithm leaves out x y ↦ x y y. The [orbit lemma](notes/2026-12-13-orbits.md) and [synchronized version](notes/2026-12-13-sync.md) give separate tests for an undecidability approach.

## A checked control

[Read the three-page note](output/pdf/unary.pdf) on deciding the known unary case, including divergent words. The [Lean comparator](formal/FrontierResearch.lean) folds self-application. The [lambda proof](formal/FrontierResearch/Lambda.lean) verifies equivalence with having a common βη reduct. The [Church-Rosser proof](formal/FrontierResearch/ChurchRosser.lean) covers arbitrary conversion paths. Its theorem `unary_equal` proves the exact unary test in both directions.

The full mixed predicate is `FrontierResearch.Lambda.Equal`. For example, the binary rule A x y = x y and the unary identity I agree by η. Neither atom takes a weak step alone.

With Python 3.12 and Lean 4.33.1, run `python3.12 scripts/check_formal.py` for [standalone verification](formal/README.md). To reproduce from a clean commit run `python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-7-check-$(date +%s)`. Use a fresh output path. [Contributing](CONTRIBUTING.md) covers ownership and evidence.
