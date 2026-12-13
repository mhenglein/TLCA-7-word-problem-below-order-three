# Working notes

Use dated files named `YYYY-MM-DD-short-topic.md` for exploratory reasoning,
meeting notes, and longer calculations. Link useful notes from canonical
records. A note is not the current scientific state until its conclusion is
integrated into the relevant `A`, `C`, `E`, or `Q` record and, when appropriate,
`STATE.md`.

Keep scratch files, credentials, private data, and extracted document images out
of Git.

## Guide to earlier work

These notes preserve proof attempts, examples and limits. See [the current paper](../output/pdf/tlca7.pdf) and [claim index](../research/INDEX.md) for the status of each result. The editable papers are in [paper](../paper).

### A proof criterion for the full question

[Four proof rules for equality below order three](../output/pdf/head.pdf) gives an exact test for a proposed finite proof. Compare the same variable, split applications, step at the head, or try both sides on a fresh variable when one atom lacks an argument. [Lean](../formal/FrontierResearch/Traces.lean) proves that such a finite proof exists exactly when the original translations are βη-convertible. See [the rules](../formal/FrontierResearch/Head.lean) and [the proof with an example of failure](2026-12-13-extensional.md).

The search can run forever on unequal pairs. For example P x = x x x gives P P, then P P P, then P P P P and so on. Comparing with D D for D x = x x generates endlessly many different pairs. One invariant excludes them all. If a second search could certify every unequal pair, running both searches in parallel would decide equality. The [undecidability proof](../output/pdf/tlca7.pdf) rules this out.

### A limit on proofs of inequality

[Two closed words whose conversion classes no finite tree automaton can separate](../output/pdf/counter.pdf) gives a fixed unequal pair of words on four proper binary letters. Every finite table gives the same state to some head reduct of the first word and some word reducing to the second. The table can depend on both inputs. This rules out three proposed representations of failure. See [the Lean proof](../formal/FrontierResearch/CounterTables.lean), [paper review](../reviews/counter-paper.md), [independent definition check](../reviews/counter-formal.md) and [clean replay](../results/counter-check.json).

### Partial results

For one nonerasing binary atom, [four states](2026-12-13-mixed-sign.md) suffice to test whether a normal form exists. Two such atoms can defeat any fixed finite table. For [two products of reversal stacks](2026-12-13-balance.md), an integer records the result instead. [Lean](../formal/FrontierResearch/Balance.lean) proves that comparing these integers decides βη equality, including the divergent case.

The [four-page paper on the closed Barendregt numerals](../output/pdf/numerals.pdf) gives a proof candidate that only zero and one can be represented by a word in the full alphabet. This would block the specific encoding in Statman's larger system. Other encodings remain possible. Lean verifies the [nonlinear case of the identity lemma](../formal/FrontierResearch/Nonlinear.lean). The full numeral theorem remains a mathematical argument.

The [first argument comparison](2026-12-13-closed-binders.md) permits every proper binary body when each binary leaf has its own first argument in the input. See the [finite tests including η](../experiments/closed_binders/README.md). A [further argument](2026-12-13-bare-k.md) allows K alongside these terms. There is no general procedure here for passing arbitrary binary heads as arguments.

The [square argument comparison](2026-12-13-transform.md) covers another family alongside K and the closed abstraction terms. It includes both W x y = x y y and B x y = x (y y) y passed freely as data. See the [separate program and test limits](../experiments/records/E006.md).

The [four-page paper and proof appendix](../output/pdf/erasing.pdf) give a mathematical decision procedure for all unary atoms together with all binary atoms that ignore one argument. The procedure handles divergent inputs. See the [independent reading](../reviews/eraser-paper.md) and [Python comparator](../experiments/erasing/README.md). The finite tests cover examples. This extension has no Lean proof yet.

The [Lark argument](2026-12-13-lark.md) proposes a comparison when L x y = x (y y) is also allowed anywhere. It tracks how often the next argument is applied to itself. The [reversal extension](2026-12-13-flip.md) adds F x y = y x. The next argument can then become the operator. See the [executable comparison](../experiments/flip/README.md). Both are ordinary proof candidates. Even this larger algorithm leaves out x y ↦ x y y. The [orbit lemma](2026-12-13-orbits.md) and [synchronized version](2026-12-13-sync.md) explain comparisons with independent or equal step counts.

### A checked control

[Read the three-page note](../output/pdf/unary.pdf) on deciding the known unary case, including divergent words. The [Lean comparator](../formal/FrontierResearch.lean) folds self-application. The [lambda proof](../formal/FrontierResearch/Lambda.lean) verifies equivalence with having a common βη reduct. The [Church-Rosser proof](../formal/FrontierResearch/ChurchRosser.lean) covers arbitrary conversion paths. Its theorem `unary_equal` proves the exact unary test in both directions.

The full mixed predicate is `FrontierResearch.Lambda.Equal`. For example, the binary rule A x y = x y and the unary identity I agree by η. Neither atom takes a weak step alone.
