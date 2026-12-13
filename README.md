# TLCA 7. The word problem below order three

**Undecidable. Two fixed binary letters suffice, even when each letter uses both arguments.** One comparison word can also be fixed.

[Read the paper (PDF)](output/pdf/tlca7.pdf) · [Editable LaTeX](paper/tlca7.tex) · [Lean proof](formal/FrontierResearch/PairResult.lean) · [Reproduce the checks](#what-is-verified)

[Richard Statman asked](https://tlca.di.unito.it/opltlca/problem7.pdf) whether one algorithm can decide βη equality for all application trees of proper unary and binary combinators. Order counts arguments. The [question](research/problem.md) permits erasure and duplication. Statman established the unary case. We use Minsky’s register simulation and Dudenhefner’s instruction convention. [Sources and prior work](sources/bibliography.md).

**What changed.** We answered the [two-letter question](research/questions/Q004.md). The same letter X does two jobs. With T it computes the next state. With itself it repeats the computation. Even [comparing consecutive inputs](research/claims/C082.md) is as hard as the halting problem.

**Limits.** The [earlier three-letter proof](output/pdf/three.pdf) also gives a forward weak reduction test and [represents every computably enumerable equivalence relation](research/claims/C076.md). We have not proved these stronger properties for the pair. [Whether a single binary letter suffices](research/questions/Q005.md) is under investigation.

## Why two letters work

Take T x y = y x and X x y = x⁷ ((x x) B(x,y)). Here x⁷ a means wrapping a in seven applications of x. The [fixed tree B](formal/FrontierResearch/Dual.lean) contains only x, y and application. Put G = X T, G₀ = G and Gᵢ₊₁ = T Gᵢ. Only the number of T prefixes varies in

    W(n) = (X X) Gₙ₊₁₀₀

Each recursive step wraps the next call in seven copies of X. If two runs reach the same state at the same time, those wrappers agree. Conversely [full βη equality forces a meeting](research/claims/C079.md), possibly at different times. A stationary target makes this enough for [the fixed comparison](research/claims/C081.md). Weak reduction alone can miss η.

For consecutive inputs, keep one bit different until halt. A one-instruction example decrements a counter and jumps back on success. Starting with one unit gives these [indices](formal/FrontierResearch/Compact.lean#L100), before adding the 100 prefixes.

    (17292, 17293) → (8646, 8647) → (8648, 8649) → (8648, 8648)

## What is verified

[Lean](formal/README.md) checks the fixed alphabet, both directions of each reduction, the two-counter diagonal argument and finite positive certificates at every height. [Page 8](output/pdf/tlca7.pdf#page=8) uses an external [Turing simulation theorem](notes/2026-12-13-fixed-sources.md) for ordinary computable enumerability and hardness. Codex wrote the proofs and papers. Both the [mathematical](reviews/pair-paper.md) and [formal](reviews/pair-formal.md) reviews are internal. We make no priority claim.

Use Python 3.12 and Lean with Lake 4.33.1. No external Lean packages are needed.

```sh
python3.12 scripts/check_formal.py
```

For a clean run with experiments, use `python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-7-check-$(date +%s)`. See the [receipt](results/pair-check.json) and [exact axiom sets](formal/audit.json).

## Papers and build instructions

The main paper gives the result and the two uses of X on page 1. Pages 2–3 prove the converse. Pages 4–7 construct the letter. Page 8 gives the reduction. Earlier papers describe their own stage of the work.

| Paper | Editable source | Typeset paper |
| --- | --- | --- |
| **Two fixed binary combinators suffice for an undecidable word problem** | [LaTeX](paper/tlca7.tex) | [PDF](output/pdf/tlca7.pdf) |
| Three fixed binary combinators suffice for an undecidable word problem | [LaTeX](paper/three.tex) | [PDF](output/pdf/three.pdf) |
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

To build all ten, replace the second command with `for f in paper/*.tex; do tectonic -o "$out" "$f" || exit 1; done`. Once the packages are cached, add `--only-cached` for offline builds. The [publication check](reviews/pair-publication.md) compares the rendered pages, text and links with the tracked PDFs.

## Research history

[State](STATE.md) · [Plan](research/PLAN.md) · [Claim index](research/INDEX.md) · [Contributing](CONTRIBUTING.md) · [Earlier results and failed approaches](notes/README.md#guide-to-earlier-work)
