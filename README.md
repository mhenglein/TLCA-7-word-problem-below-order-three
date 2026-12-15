# TLCA 7. The word problem below order three

**Undecidable. Two fixed binary letters suffice, even when each letter uses both arguments.** One comparison word can also be fixed.

[Read the paper (PDF)](output/pdf/tlca7.pdf) · [Editable LaTeX](paper/tlca7.tex) · [Lean proof](formal/FrontierResearch/PairResult.lean) · [Reproduce the checks](#what-is-verified)

For `P x y = x (y V₁ … V_d)`, [a final y suffices at every length](notes/2026-12-14-sole-uniform-duo.md). For d ≥ 1, if V_d = y, every earlier slot may be any application tree on x and y. The algorithm decides βη equality of two finite nonempty words on P even if both diverge. The [review](reviews/sole-uniform-duo.md) separates the written proof from the supporting Lean lemmas and finite tests. The unrestricted one-letter problem remains open.

The last slot can also be [an application B y](notes/2026-12-15-sole-intact.md) when d ≥ 4 and B has at least three applications on its left spine. In earlier slots, count left edges to an x that is a whole slot or a right child. At least one such x must occur. No right-child x in B may cost less than that minimum. Complementary slots may both be y, including the middle case. The written decision covers two divergent words.

The [earlier test](notes/2026-12-14-sole-uniform-wrap.md) excluded these complementary slots. [Lean checks a collision](notes/SoleUniformWrap.lean) and a [square example](notes/2026-12-15-sole-intact-square.md) explains why the decision must consider the whole repeated mark. See the [proof review](reviews/sole-intact.md).

For one letter, the [joint address test](notes/2026-12-14-sole-uniform-pair.md) and [sibling comparisons](notes/2026-12-14-sole-uniform-sibling.md) settle more cases. These are sufficient tests with ordinary proofs. The unrestricted one-letter case remains open.

[New one-letter cases](notes/2026-12-14-sole-uniform-guide.md) include every right comb V in P x y = x (y V) and a [mixed family with unbounded jumps](notes/2026-12-14-sole-uniform-jumps.md). The decisions are ordinary proofs with supporting Lean lemmas. The unrestricted one-letter question remains open.

[Every list of leaves](notes/2026-12-14-sole-uniform-leaves.md) is now covered for P x y = x (y V₁ … V_d). Arbitrary earlier arguments are allowed if the list ends in [a block of leaves containing both x and y](notes/2026-12-14-sole-uniform-leading.md). A [further criterion](notes/2026-12-14-sole-uniform-overlap.md) allows arbitrary trailing trees under three position tests. A [finite path test](notes/2026-12-14-sole-uniform-branches.md) even covers some lists with no single leaves. These are ordinary proofs with supporting Lean lemmas. The unrestricted one-letter question remains open.

**One-letter extension.** [A uniform decision procedure](notes/2026-12-14-sole-uniform-guide.md) now handles P x y = x (y x V₂ … V_d) for every d ≥ 1 and arbitrary remaining arguments, including when both words diverge. The [ground](notes/2026-12-14-sole-uniform-ground-pump.md) and [unary](notes/2026-12-14-sole-uniform-decision.md) arguments remove the earlier need for a count depending on P. The [two-slot proof](notes/2026-12-14-sole-uniform-two.md) covers the shorter case.

[Another family](notes/2026-12-14-sole-uniform-layer.md) permits arbitrary earlier arguments when the last two are x and y in either order and d ≥ 5. These are ordinary proofs. Lean checks supporting lemmas. [Review and limits](reviews/sole-uniform-layer.md) · [Experiments](experiments/sole_uniform/README.md)

[Richard Statman asked](https://tlca.di.unito.it/opltlca/problem7.pdf) whether one algorithm can decide βη equality for all application trees of proper unary and binary combinators. Order counts arguments. The [question](research/problem.md) permits erasure and duplication. Statman established the unary case. We use Minsky’s register simulation and Dudenhefner’s instruction convention. [Sources and prior work](sources/bibliography.md).

**What changed.** [Lean now checks the simulation](formal/FrontierResearch/PairTape.lean) from any supplied binary Turing table to both two-letter comparisons. The same letter X does two jobs. With T it computes the next state. With itself it repeats the computation. Even [comparing consecutive inputs](research/claims/C082.md) is as hard as the halting problem.

**[The unrestricted one-letter question](research/questions/Q005.md) remains open.** The remaining cases involve two divergent inputs outside the covered families. Earlier arguments for particular growth conditions appear in the [working paper](output/pdf/length.pdf) and [C142](research/claims/C142.md).

Lean checks the [length comparison](formal/FrontierResearch/RelativeLength.lean) and [downward induction](formal/FrontierResearch/ProofDescent.lean). A [simpler endpoint test](research/claims/C143.md) only asks whether the final index is missing from the current set. Larger indices may still be present. The concrete decisions have ordinary proofs.

For the same form of P, the [stack equation paper](output/pdf/equations.pdf) now gives a [uniform decision](research/claims/C129.md) whenever no V contains x x, y y or (y U) y. The algorithm needs only finitely many equations, even when expanding one of them reaches infinitely many others. [Editable LaTeX](paper/equations.tex).

The key is the number of child choices needed to reach a larger index. One increase is cheap. A second needs quadratically many choices. Lean checks the [conversion step](formal/FrontierResearch/SolePrefix.lean#L148) and the restriction rules for [one exit](formal/FrontierResearch/SingleExit.lean#L192) and [several exits](formal/FrontierResearch/ManyExits.lean#L107). [Lean also checks how a path transfers to an equal tree](formal/FrontierResearch/ExitTrace.lean#L94). The index bounds and the decision procedure have ordinary proofs.

A [second decision](research/claims/C135.md) allows each V to be x, y, Lᵖ(x) or Lᵖ(xᵐy), where L(U) = (y U) y and xᵐy means m nested applications of x to y. Each position can use different positive p and m. Equal inputs have the same shortest distance to a visible target. Each layer adds to that distance, even if it copies its input. This yields a finite bound on comparisons. [Paper](output/pdf/distance.pdf) · [LaTeX](paper/distance.tex) · [Earlier case p=1](output/pdf/powers.pdf) · [Case through m=1 for p=1](output/pdf/requests.pdf#page=9).

[Lean](formal/FrontierResearch/FrameBound.lean) checks two abstract steps, the height bound and the repetition of part of a comparison. The distance calculation and its use for the actual letters have [ordinary proofs](research/claims/C136.md).

The [repeated-argument paper](output/pdf/copies.pdf) treats x (y x … x) with any positive number of x arguments. A [separate argument](research/claims/C122.md) handles x (y x y).

The [one-letter paper](output/pdf/sole.pdf) gives three Lean-checked decisions for P x y = (x x) B(x,y). The [latest](formal/FrontierResearch/SoleSiteDecide.lean#L73) bounds height only where an argument can change. The [four-page paper](output/pdf/subterm.pdf) handles [nested calls under two syntax tests](research/claims/C105.md). Lean checks [the key inequality](formal/FrontierResearch/SoleSubterm.lean#L244). The finite search for this class has an ordinary proof.

[When one recursive call need not advance](output/pdf/origin.pdf) gives a [Lean-checked rule](formal/FrontierResearch/SoleOrigin.lean#L93) for P x y = (x x) (y G). If a saturated state has no predecessor, compare it with the other state at a single time determined by rank. A [branching family with squares](research/claims/C110.md) uses this rule in an ordinary decision proof.

For any such G, [one question suffices](research/claims/C113.md). Given a and t, is t equal to w G(a,w) for some w? A [shorter candidate](research/claims/C112.md) gives the converse reduction. Composing the two reductions can repeat the same question. [One finite list of ground equations](research/claims/C115.md) covers all the tests generated on a true input. A [direct comparison](research/claims/C116.md) instead tracks the smallest common height and rejects repeated pairs. Infinite nonrepeating branches remain open. These are ordinary proofs.

## Why two letters work

Take T x y = y x and X x y = x⁷ ((x x) B(x,y)). Here x⁷ a means wrapping a in seven applications of x. The [fixed tree B](formal/FrontierResearch/Dual.lean) contains only x, y and application. Put G = X T, G₀ = G and Gᵢ₊₁ = T Gᵢ. Only the number of T prefixes varies in

    W(n) = (X X) Gₙ₊₁₀₀

Each recursive step wraps the next call in seven copies of X. If two runs reach the same state at the same time, those wrappers agree. Conversely [full βη equality forces a meeting](research/claims/C079.md), possibly at different times. A stationary target makes this enough for [the fixed comparison](research/claims/C081.md). Weak reduction alone can miss η.

For consecutive inputs, keep one bit different until halt. A one-instruction example decrements a counter and jumps back on success. Starting with one unit gives these [indices](formal/FrontierResearch/Compact.lean#L100), before adding the 100 prefixes.

    (17292, 17293) → (8646, 8647) → (8648, 8649) → (8648, 8648)

The [earlier three-letter proof](output/pdf/three.pdf) also gives a forward weak reduction test and [represents every computably enumerable equivalence relation](research/claims/C076.md). These stronger properties remain unproved for the pair.

## What is verified

[Lean](formal/README.md) checks the fixed alphabet, both directions of each reduction, the two-counter diagonal argument and finite positive certificates at every height. [The simulation](notes/minsky-1967.md) implements Minsky’s Theorem 14.1-1 for a specified tape model. [Page 8](output/pdf/tlca7.pdf#page=8) explains which ordinary computability facts still enter the classical statement. Codex wrote the proofs and papers. Both the [mathematical](reviews/pair-paper.md) and [formal](reviews/pair-formal.md) reviews are internal. The same applies to the [one-letter paper review](reviews/site-paper.md), [formal review](reviews/site-formal.md) and [simulation audit](reviews/sole-tape.md). We make no priority claim.

Use Python 3.12 and Lean with Lake 4.33.1. No external Lean packages are needed.

```sh
python3.12 scripts/check_formal.py
```

For a clean run with experiments, use `python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-7-check-$(date +%s)`. See the [combined receipt](results/gap-check.json), [replay record](research/approaches/A323.md) and [exact axiom sets](formal/audit.json).

## Papers and build instructions

The main paper gives the result and the two uses of X on page 1. Pages 2–3 prove the converse. Pages 4–7 construct the letter and give the reduction. Page 8 describes the Lean proof and its scope. Earlier papers describe their own stage of the work.

| Paper | Editable source | Typeset paper |
| --- | --- | --- |
| **Two fixed binary combinators suffice for an undecidable word problem** | [LaTeX](paper/tlca7.tex) | [PDF](output/pdf/tlca7.pdf) |
| A Turing table on two counters | [LaTeX](paper/minsky-1967.tex) | [PDF](output/pdf/minsky-1967.pdf) |
| Counting back to a shared argument · working paper | [LaTeX](paper/length.tex) | [PDF](output/pdf/length.pdf) |
| A distance bound for one binary combinator · working paper | [LaTeX](paper/distance.tex) | [PDF](output/pdf/distance.pdf) |
| Nested requests in a one-letter word problem · working paper | [LaTeX](paper/powers.tex) | [PDF](output/pdf/powers.pdf) |
| A growing argument in a one-letter word problem · working paper | [LaTeX](paper/requests.tex) | [PDF](output/pdf/requests.pdf) |
| A finite test for an infinite family of stack equations · working paper | [LaTeX](paper/equations.tex) | [PDF](output/pdf/equations.pdf) |
| A binary combinator that passes back repeated arguments · working paper | [LaTeX](paper/copies.tex) | [PDF](output/pdf/copies.pdf) |
| Comparing one recursive binary combinator · working paper | [LaTeX](paper/sole.tex) | [PDF](output/pdf/sole.pdf) |
| When one recursive call need not advance · working paper | [LaTeX](paper/origin.tex) | [PDF](output/pdf/origin.pdf) |
| Nested calls in a one-letter word problem · working paper | [LaTeX](paper/subterm.tex) | [PDF](output/pdf/subterm.pdf) |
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
out="$(mktemp -d /tmp/TLCA-7-papers.XXXXXXXX)"
export SOURCE_DATE_EPOCH=1797120000
tectonic -Z deterministic-mode -o "$out" paper/tlca7.tex
```

For the latest paper use `paper/length.tex` in the same command. To build all twenty, replace the last command with `for f in paper/*.tex; do tectonic -Z deterministic-mode -o "$out" "$f" || exit 1; done`. Once the packages are cached, add `--only-cached` for offline builds. See the [earlier publication check](reviews/edge-publication.md), [nested-call readback](reviews/subterm-publication.md), [call theorem readback](reviews/origin-publication.md), [repeated-argument checks](reviews/copies-publication.md), [first stack edition](reviews/equations-publication.md), [extended edition](reviews/equations-extension.md), [growing requests](reviews/requests-paper.md), [the appendix](reviews/sole-substitute-paper.md), [nested requests](reviews/sole-powers-paper.md), [the distance proof](reviews/sole-distance-paper.md), [the growing index proof](reviews/sole-length-paper.md), [the extension](reviews/sole-ceiling-paper.md) [the second use of descent](reviews/sole-column.md) and [two separate bounds](reviews/sole-order-paper.md).

## Research history

[State](STATE.md) · [Plan](research/PLAN.md) · [Claim index](research/INDEX.md) · [Contributing](CONTRIBUTING.md) · [Earlier results and failed approaches](notes/README.md#guide-to-earlier-work)
