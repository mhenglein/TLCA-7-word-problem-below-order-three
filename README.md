# TLCA 7. The word problem below order three

**Three fixed binary combinators suffice for an undecidable word problem.** Even the word on the right can be fixed. On the left only the number of T prefixes changes. Each combinator uses both arguments.

[Paper and appendices](output/pdf/tlca7.pdf) · [LaTeX source](paper/tlca7.tex) · [Statman's question](https://tlca.di.unito.it/opltlca/problem7.pdf) · [Definitions](research/problem.md) · [Fixed theorem](research/claims/C066.md) · [Sources](sources/bibliography.md)

## What one prefix can do

Let T x y = y x and G = D T. Write G₀ = G and Gₙ₊₁ = T Gₙ. With P x y = (x x) A(y), set

    W(n) = (P P) Gₙ.

The tree A contains only copies of y. The [representation theorem](research/claims/C067.md) makes A compute one arithmetic step from the number of prefixes. Writing W again after that step permits repetition. Full βη equality of two such words holds exactly when their two numerical trajectories meet, provided both stay above the computed threshold. The two times can differ.

Choose the arithmetic for one universal machine. On input n, each of these tests is as hard as halting and has an enumerable set of positive cases.

* Is W(n) βη-equal to a single fixed word W(H)?
* Is W(n) βη-equal to W(n+1)?
* Can W(n) reach W(H) using only forward weak steps?

The conclusion for the [original mixed question](research/claims/C064.md) follows by inclusion. No general equivalence between weak rewriting and full conversion is assumed.

Without P, equality is [decidable for every tree built from T and G](research/claims/C070.md). Each such tree reduces to T or G with some number of T prefixes. Whether two binary letters suffice when they can occur freely remains open.

## A small example

The machine with one instruction decrements its first counter and jumps to zero on success. Starting with one unit, the two initial heights differ by one prefix. Our [verified example](formal/FrontierResearch/Compact.lean) uses 36 table rows.

    (17292, 17293) → (8646, 8647) → (8648, 8649) → (8648, 8648)

A step consumes the unit. The next reaches the missing address. The final step clears the bit. An infinite run keeps opposite parities at all pairs of times. This example illustrates the adjacent test on a small machine. The complete problems use the fixed universal program.

## What is verified

* [Lean](formal/README.md) checks the reduction for every finite program and initial configuration. The input type allows erasure and duplication. All three constructed letters use both arguments. [Compact.fixed](formal/FrontierResearch/Compact.lean) proves the three equivalences on the same inputs. [Enumerate.equal_iff](formal/FrontierResearch/Enumerate.lean) gives a total test of finite witnesses for every pair of mixed words.
* Lean builds [one two-counter interpreter](formal/FrontierResearch/Universal.lean) and proves [hardness and the diagonal argument](research/claims/C072.md) for all three tests. It checks both directions of [completeness at selected heights](research/claims/C073.md). Appendix D gives the direct proof. The [change from two counters to ordinary computability](notes/2026-12-13-fixed-sources.md) uses Minsky's simulation and the branch convention in Dudenhefner.
* [Representing every enumerable equivalence relation](notes/2026-12-13-universal.md) uses a second entry into the same machine. Lean verifies the [transfer from a return-state condition](formal/FrontierResearch/Checkpoint.lean). The program implementing the universal stage routine is described mathematically.

With Python 3.12, Lean and Lake 4.33.1 installed, run the following from the repository root. No external Lean package is required.

```sh
python3.12 scripts/check_formal.py
```

For fresh sources, all experiments and the formal checks, use `python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-7-check-$(date +%s)` with a new output directory. See the [clean receipt](results/universal-check.json), [check scope](research/approaches/A095.md) and [exact axiom inventory](formal/audit.json). The expanded words can be enormous.

Codex developed the construction, Lean proof and paper. Internal readers checked the [main paper](reviews/fixed-paper.md), [formal reduction](reviews/fixed-formal.md), [diagonal appendix](reviews/diagonal-paper.md) and [source machine](reviews/universal-formal.md). We make no priority or external peer-review claim.

## Papers and build instructions

The first paper gives the current answer. The earlier papers record separate results and attempts. Statements there about the main problem being open describe that earlier stage.

| Paper | Editable source | Typeset paper |
| --- | --- | --- |
| **Three fixed binary combinators suffice for an undecidable word problem** | [LaTeX](paper/tlca7.tex) | [PDF](output/pdf/tlca7.pdf) |
| Four proof rules for equality below order three | [LaTeX](paper/head.tex) | [PDF](output/pdf/head.pdf) |
| Two names for equality below order three | [LaTeX](paper/two.tex) | [PDF](output/pdf/two.pdf) |
| Disjunction below order three | [LaTeX](paper/disjoin.tex) | [PDF](output/pdf/disjoin.pdf) |
| Two closed words whose conversion classes no finite tree automaton can separate | [LaTeX](paper/counter.tex) | [PDF](output/pdf/counter.pdf) |
| Recovering a word from its self-application | [LaTeX](paper/tagged.tex) | [PDF](output/pdf/tagged.pdf) |
| Comparing unary and erasing binary combinators · ordinary proof | [LaTeX](paper/erasing.tex) | [PDF](output/pdf/erasing.pdf) |
| Which Barendregt numerals can proper combinators below order three express? · proof candidate | [LaTeX](paper/numerals.tex) | [PDF](output/pdf/numerals.pdf) |
| Folding self-application in unary words | [LaTeX](paper/unary.tex) | [PDF](output/pdf/unary.pdf) |

Each source is self-contained. References are inline. From the repository root with Tectonic 0.17.0, rebuild the main paper in a fresh directory.

```sh
out="$(mktemp -d)"
tectonic -o "$out" paper/tlca7.tex
```

To build all nine, replace the second command with `for f in paper/*.tex; do tectonic -o "$out" "$f" || exit 1; done`. Once the packages are cached, add `--only-cached` for offline builds. The [publication check](reviews/latex.md) compares the rendered pages, text and links with the tracked PDFs.

## Research history

[State](STATE.md) · [Plan](research/PLAN.md) · [Claim index](research/INDEX.md) · [Contributing](CONTRIBUTING.md)

<details>
<summary>Earlier results, limits of other approaches and the unary control</summary>

### A proof criterion for the full question

[Four proof rules for equality below order three](output/pdf/head.pdf) gives an exact test for a proposed finite proof. Compare the same variable, split applications, step at the head, or try both sides on a fresh variable when one atom lacks an argument. [Lean](formal/FrontierResearch/Traces.lean) proves that such a finite proof exists exactly when the original translations are βη-convertible. See [the rules](formal/FrontierResearch/Head.lean) and [the proof with an example of failure](notes/2026-12-13-extensional.md).

The search can run forever on unequal pairs. For example P x = x x x gives P P, then P P P, then P P P P and so on. Comparing with D D for D x = x x generates endlessly many different pairs. One invariant excludes them all. If a second search could certify every unequal pair, running both searches in parallel would decide equality. The reduction above rules this out.

### A limit on proofs of inequality

[Two closed words whose conversion classes no finite tree automaton can separate](output/pdf/counter.pdf) gives a fixed unequal pair of words on four proper binary letters. Every finite table gives the same state to some head reduct of the first word and some word reducing to the second. The table can depend on both inputs. This rules out three proposed representations of failure. See [the Lean proof](formal/FrontierResearch/CounterTables.lean), [paper review](reviews/counter-paper.md), [independent definition check](reviews/counter-formal.md) and [clean replay](results/counter-check.json).

### Partial results

For one nonerasing binary atom, [four states](notes/2026-12-13-mixed-sign.md) suffice to test whether a normal form exists. Two such atoms can defeat any fixed finite table. For [two products of reversal stacks](notes/2026-12-13-balance.md), an integer records the result instead. [Lean](formal/FrontierResearch/Balance.lean) proves that comparing these integers decides βη equality, including the divergent case.

The [four-page paper on the closed Barendregt numerals](output/pdf/numerals.pdf) gives a proof candidate that only zero and one can be represented by a word in the full alphabet. This would block the specific encoding in Statman's larger system. Other encodings remain possible. Lean verifies the [nonlinear case of the identity lemma](formal/FrontierResearch/Nonlinear.lean). The full numeral theorem remains a mathematical argument.

The [first argument comparison](notes/2026-12-13-closed-binders.md) permits every proper binary body when each binary leaf has its own first argument in the input. See the [finite tests including η](experiments/closed_binders/README.md). A [further argument](notes/2026-12-13-bare-k.md) allows K alongside these terms. There is no general procedure here for passing arbitrary binary heads as arguments.

The [square argument comparison](notes/2026-12-13-transform.md) covers another family alongside K and the closed abstraction terms. It includes both W x y = x y y and B x y = x (y y) y passed freely as data. See the [separate program and test limits](experiments/records/E006.md).

The [four-page paper and proof appendix](output/pdf/erasing.pdf) give a mathematical decision procedure for all unary atoms together with all binary atoms that ignore one argument. The procedure handles divergent inputs. See the [independent reading](reviews/eraser-paper.md) and [Python comparator](experiments/erasing/README.md). The finite tests cover examples. This extension has no Lean proof yet.

The [Lark argument](notes/2026-12-13-lark.md) proposes a comparison when L x y = x (y y) is also allowed anywhere. It tracks how often the next argument is applied to itself. The [reversal extension](notes/2026-12-13-flip.md) adds F x y = y x. The next argument can then become the operator. See the [executable comparison](experiments/flip/README.md). Both are ordinary proof candidates. Even this larger algorithm leaves out x y ↦ x y y. The [orbit lemma](notes/2026-12-13-orbits.md) and [synchronized version](notes/2026-12-13-sync.md) explain comparisons with independent or equal step counts.

### A checked control

[Read the three-page note](output/pdf/unary.pdf) on deciding the known unary case, including divergent words. The [Lean comparator](formal/FrontierResearch.lean) folds self-application. The [lambda proof](formal/FrontierResearch/Lambda.lean) verifies equivalence with having a common βη reduct. The [Church-Rosser proof](formal/FrontierResearch/ChurchRosser.lean) covers arbitrary conversion paths. Its theorem `unary_equal` proves the exact unary test in both directions.

The full mixed predicate is `FrontierResearch.Lambda.Equal`. For example, the binary rule A x y = x y and the unary identity I agree by η. Neither atom takes a weak step alone.

</details>
