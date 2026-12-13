# TLCA 7. The word problem below order three

**Undecidable, even with three fixed binary letters and one fixed comparison word.**

[Read the paper (PDF)](output/pdf/tlca7.pdf) · [Editable LaTeX](paper/tlca7.tex) · [Lean proof](formal/FrontierResearch/CeerUniversal.lean) · [Reproduce the checks](#what-is-verified)

[Richard Statman asked](https://tlca.di.unito.it/opltlca/problem7.pdf) whether one algorithm can decide βη equality of all applicative words over proper unary and binary combinators. Order counts arguments. The [question](research/problem.md) allows erasure and duplication. Statman established the unary case. We use Minsky’s register simulation and Dudenhefner’s machine convention. [Sources and prior work](sources/bibliography.md).

**What changed.** All three letters use both arguments. Only the number of prefixes varies. Comparing consecutive heights is already as hard as the halting problem. The [same sequence](research/claims/C076.md) represents every computably enumerable equivalence relation. For each such relation, one computable map sends each input to a height. Two inputs are related exactly when their words are equal. This uses an orbit description credited to [Ershov](notes/2026-12-13-universal.md).

**Still open.** [Do two letters suffice?](research/questions/Q004.md) No word over T and D can equal [the recursive operator or any of its calls](research/claims/C078.md). A different encoding might work.

## What one prefix can do

Let T x y = y x, G = D T and Gₙ₊₁ = T Gₙ with G₀ = G. Set P x y = (x x) A(y) and W(n) = (P P) Gₙ. A tree of copies of y computes [one arithmetic step](research/claims/C067.md). The recursive head repeats it. Equality means the two trajectories meet, possibly at different times. Tracking the base as well as the height makes this true [at every input](formal/FrontierResearch/DataOrbit.lean).

All three tests are [computably enumerable complete](research/claims/C074.md) under computable many-one reductions.

* Is W(n) βη-equal to a fixed W(H)?
* Is W(n) βη-equal to W(n+1)?
* Can W(n) reach W(H) by forward weak steps?

Weak steps alone can miss η. The third test uses a stationary target.

## A small example

A one-instruction machine decrements its first counter and jumps back on success. From one unit the [two heights](formal/FrontierResearch/Compact.lean) meet when cleanup clears the final bit.

    (17292, 17293) → (8646, 8647) → (8648, 8649) → (8648, 8648)

## What is verified

Lean checks [the original reduction](research/claims/C064.md), [all three tests on every height](formal/FrontierResearch/Raw.lean) and [universality on one alphabet](formal/FrontierResearch/CeerUniversal.lean). It proves recognition, reductions and the diagonal argument in one two-counter model. The [change to Turing machines](notes/2026-12-13-fixed-sources.md) and [uniform indexing argument](notes/2026-12-13-universal.md) are ordinary mathematics. See the [Lean guide](formal/README.md).

Use Python 3.12 and Lean with Lake 4.33.1. No external Lean packages are needed.

```sh
python3.12 scripts/check_formal.py
```

For a clean run including tests and experiments, use `python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-7-check-$(date +%s)`. See [the receipt](results/all-check.json) and [exact axiom sets](formal/audit.json).

Codex developed the proof, paper and Lean code. The [mathematical](reviews/all-paper.md) and [formal](reviews/all-formal.md) reviews are internal. No priority or external peer-review claim is made.

## Papers and build instructions

The first four pages of the main paper give the answer. Appendices A–G give the construction, stronger results and limits. The earlier papers record separate results and attempts. Statements there about the main problem being open describe that earlier stage.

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

[State](STATE.md) · [Plan](research/PLAN.md) · [Claim index](research/INDEX.md) · [Contributing](CONTRIBUTING.md) · [Earlier results and failed approaches](notes/README.md#guide-to-earlier-work)
