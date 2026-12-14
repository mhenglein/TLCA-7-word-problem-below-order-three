# Research state

**Paused draft.** [A335](research/approaches/A335.md) records the scope, checks and remaining release work. The retention result is pending integration.

**Two fixed non-erasing binary letters suffice.** [C081](research/claims/C081.md) and [C082](research/claims/C082.md) give computably enumerable complete equality tests against one fixed word and between consecutive indices. The original problem therefore remains undecidable on this alphabet alone.

[Paper](output/pdf/tlca7.pdf) · [LaTeX](paper/tlca7.tex) · [Lean](formal/FrontierResearch/PairResult.lean) · [Blind review](reviews/pair-paper.md) · [Formal review](reviews/pair-formal.md) · [Replay](research/approaches/A169.md) · [Publication](reviews/site-publication.md)

The [loop](research/claims/C079.md) turns simultaneous meetings into equality and forces a meeting at possibly different times in the converse direction. The [arithmetic](research/claims/C080.md) uses the same letter with a different argument. This suffices for the two tests. It does not supply the older weak path or universal equivalence results for this pair. [C083](research/claims/C083.md) formalizes the two-counter simulation of a supplied binary Turing table. [C084](research/claims/C084.md) connects it to the pair on both arbitrary tapes and unary inputs. The [scope note](notes/2026-12-13-fixed-sources.md#the-same-interpreter-for-the-pair) separates external coding and classical computability facts.

## One fixed letter

[Q005](research/questions/Q005.md) asks whether a single binary atom can have an undecidable word problem. The gap concerns two non-normalizing inputs for a non-erasing atom. [C085](research/claims/C085.md) blocks direct replacement of T and X. [C086](research/claims/C086.md) bounds the two comparison times for some recursive calls. [C087](research/claims/C087.md) gives a decision for all P x y = (x x) A(y). [C088](research/claims/C088.md) permits an immediate split at equal final ranks when the update starts at y at positive depth. [C089](research/claims/C089.md) verifies the decision for a larger grammar, including (y x) y. [C090](research/claims/C090.md) handles every prefix length for (y (y^m x)) y, including the example with an infinite chain of optional comparisons. A necessary step on a bare ending must either match a bounded argument or admit a cheaper split. [C091](research/claims/C091.md) reports a collision for a different update. The [root exception](research/approaches/A141.md) and [height test at bare endings](research/claims/C092.md) are separate ordinary arguments. The latter covers the colliding update.

[C093](research/claims/C093.md) uses the weight of a single path to decide B=y (x^m z) for either leaf z and every m≥1. [C094](research/claims/C094.md) extends the decision to z=y y by lowering the charge on literal squares. The weight estimates are ordinary arguments, outside the Lean results.

[C095](research/claims/C095.md) bounds the height at applications with a partial operator. This gives a Lean decision including B=y (x^m G(y)) for m≥1 and any non-leaf G made of y. A different [finite comparison](research/claims/C096.md) covers all single left-associated bodies. [C097](research/claims/C097.md) permits arbitrary later arguments when the first two positions on each left spine contain only leaves. [C098](research/claims/C098.md) permits large sites with two saturated data, including B=y ((x y) (y y)). These last three are ordinary arguments. [C099](research/claims/C099.md) is a Lean theorem about proof cost on all open words. [C100](research/claims/C100.md) applies it to compare recursive calls containing a copy of themselves by an ordinary argument. General P remains open. [Issue 281](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/281) records the integration and verification of [A169](research/approaches/A169.md).

[C101](research/claims/C101.md) bounds the rank of every call argument in a nested grammar. [C102](research/claims/C102.md) lets the stored arguments exceed the comparison rank and covers calls on arbitrary trees of the current state. These two results are ordinary mathematics. The [integration record](research/approaches/A185.md) separates them from the earlier Lean proofs. [Issue 297](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/297) records the public checks.

[C103](research/claims/C103.md) resolves the example where the final ranks coincide. [C104](research/claims/C104.md) gives the Lean subterm lemma. At a pair of calls the comparison can restart at the entire body with a smaller proof. [C105](research/claims/C105.md) uses this to decide a grammar with arbitrarily deep call nesting under two effective tests. The finite search itself has an ordinary proof. See the [four-page working paper](output/pdf/subterm.pdf), [LaTeX](paper/subterm.tex), [Lean statement](formal/FrontierResearch/SoleSubterm.lean#L244), [review](reviews/subterm-paper.md), [formal reading](reviews/subterm-formal.md) and [integration record](research/approaches/A192.md). [Issue 304](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/304) tracks the public revision and checks. [C106](research/claims/C106.md) handles the particular failure on page 4 by comparing a growing stored argument against a shrinking subtree. [C107](research/claims/C107.md) reduces the second test to a restriction on literal bare endings. [C108](research/claims/C108.md) permits a full tree of independent branches of the form (y C(U)) V. Only the other input has to get smaller. All three are ordinary proofs. The original counterexample to the earlier bound remains valid. [Issue 309](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/309) records the verification and handoff for [A197](research/approaches/A197.md).

[C109](research/claims/C109.md) permits a right square at any depth of the branching grammar. [C110](research/claims/C110.md) permits it on either side, even when this produces genuine doubled states. Both decisions are ordinary proofs. [C111](research/claims/C111.md) verifies the key step in Lean for any update y G. A saturated state unequal to every update permits comparison with the original opposing state. It is enough to calculate one rank difference. The [paper](output/pdf/origin.pdf), [LaTeX](paper/origin.tex), [Lean criterion](formal/FrontierResearch/SoleOrigin.lean#L93), [proof reading](reviews/origin-paper.md), [formal reading](reviews/sole-origin.md) and [verification](research/approaches/A209.md) give the precise conditions. [C112](research/claims/C112.md) replaces the semantic condition by one remaining conversion test using a shorter candidate. [C113](research/claims/C113.md) reduces every equality in this family to finitely many smaller image questions. The two reductions can loop when combined. Both have ordinary proofs. [Issue 316](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/316) records the main SHA and checks for [A204](research/approaches/A204.md).

[C114](research/claims/C114.md) gives a further ordinary result. With one P x y=(x x) B, if B is an application containing y, weak convertibility coincides with full βη conversion on closed words. [The proof](notes/2026-12-14-sole-weak.md) covers B=x G even when two doubles coincide and the inputs differ. This does not decide weak conversion. [Issue 330](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/330) records public integration and checks for [A218](research/approaches/A218.md).

[C115](research/claims/C115.md) gives a finite list of ground equations sufficient throughout a true image expansion. [C116](research/claims/C116.md) uses a different comparison with the original argument. It calculates the least common height at the first matching rank. A repeated pair refutes that comparison. Infinite nonrepeating failures are still possible in principle.

[C117](research/claims/C117.md) removes fresh tests for two classes of short left spines. [C118](research/claims/C118.md) decides all closed words on x (y x), including two divergent inputs. [C119](research/claims/C119.md) generalizes the decision to x (y x … x) with an arbitrary positive number of copies fixed for both words. The [paper](output/pdf/copies.pdf), [source](paper/copies.tex), [independent reading](reviews/copies-paper.md) and [verification](reviews/copies-publication.md) distinguish this ordinary argument from the earlier formal four rules. [C120](research/claims/C120.md) permits each subsequent argument to vary after two x arguments. The calculation on x (y x y) requests its own answer. [C122](research/claims/C122.md) resolves that case with three equations for finite expressions. See the [independent reading](reviews/sole-self-product.md) and [issue 351](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/351). The [nested argument proof](research/claims/C123.md) replaces recursive stack requests by a bounded set of equations under two explicit tests. See the [review](reviews/sole-raw-values.md) and [issue 354](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/354). See [A230](research/approaches/A230.md) and [issue 342](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/342) for integrated scope and readback.

[C121](research/claims/C121.md) verifies the first family of C117 in [Lean](formal/FrontierResearch/SolePrefix.lean#L148), including arbitrary free variables and right subtrees. The [independent reading](reviews/sole-prefix.md) checks both directions and the divergent controls. [A236](research/approaches/A236.md) records the [combined replay](results/prefix-check.json) of 122 modules, including the two-letter reductions and Minsky simulation. The value algorithms remain ordinary proofs.

[C124](research/claims/C124.md) decides some lists of nested arguments even when forward expansion reaches infinitely many equations. The [original edition](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/8cde4930d638046484ff68ecb3f71e4c91a02fed/output/pdf/equations.pdf), [LaTeX](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/8cde4930d638046484ff68ecb3f71e4c91a02fed/paper/equations.tex), [reading](reviews/equations-paper.md) and [publication check](reviews/equations-publication.md) explain the boundary. [C125](research/claims/C125.md) verifies the single-exit lemma for binary trees. See the [formal audit](reviews/single-exit.md). The [combined replay](research/approaches/A249.md) covers all 1,828 named declarations across 123 modules. [Issue 361](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/361) records public readback. [Issue 362](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/362) led to a different choice of retained equations.

[C126](research/claims/C126.md) omits the equation that branches. [C127](research/claims/C127.md) follows the address of a reachable marker when a jump can skip several levels. See [the first reading](reviews/sole-earlier.md) and [the reading of the address proof](reviews/sole-route.md). [C128](research/claims/C128.md) proves the abstract restriction lemma under explicit assumptions on the paths. See the [formal reading](reviews/many-exits.md), [combined replay](research/approaches/A256.md) of 1,842 declarations and 124 modules and [issue 368](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/368). A maximal pair preceded by another record can fail both tests of C127.

[C129](research/claims/C129.md) removes both tests. For P x y=x (y x x V₃ … V_d), d≥3, it suffices to exclude x x, y y and (y U) y inside the tails. An increase can be reached with linearly many child choices, but two increases require quadratically many. [Alignment](reviews/sole-align.md) is needed to make this distinction hold up to equality. See the [path estimates](reviews/sole-cost.md), [extended working paper](output/pdf/equations.pdf), [source](paper/equations.tex), [independent reading](reviews/equations-extension.md), [verification](research/approaches/A262.md) and [issue 374](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/374). The new decision is an ordinary proof. The C129 release had the same formal files as the preceding replay.

[C130](research/claims/C130.md) admits a different list of tails after the two x arguments, with (y x) y at any number of positions among leaves. The [paper](output/pdf/requests.pdf), [editable LaTeX](paper/requests.tex), [argument review](reviews/sole-relay.md), [article reading](reviews/requests-paper.md) and [controls](research/approaches/A273.md) describe the ordinary decision. [C131](research/claims/C131.md) verifies the address calculation used in C129 for the abstract ground equations. See [the formal reading](reviews/exit-trace.md) and [the replay](research/approaches/A272.md), covering 1,852 declarations and 125 modules. [Issue 386](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/386) records the check on public main.

[C132](research/claims/C132.md) adds (y (x y)) y to the choices in C130. Two issues now occur together. Even an index-zero request can change its parameter, and the stack products can lead to unbounded indices. The [appendix](output/pdf/requests.pdf#page=9) and [source](paper/requests.tex) give an ordinary proof. See the separate reviews of [the exceptional constant](reviews/sole-substitute-cut.md), [termination](reviews/sole-substitute-path.md) and [the appendix](reviews/sole-substitute-paper.md). [A280](research/approaches/A280.md) records controls and [issue 392](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/392) records the released revision. The formal result used here is [C121](research/claims/C121.md).

[C133](research/claims/C133.md) allows (y (xᵐy)) y for any positive m, independently at each position. The [working paper](output/pdf/powers.pdf) and [editable source](paper/powers.tex) describe why the indices of new requests inside an argument decrease. A test on a short right path distinguishes terms that give only stars along their left sides. This is an ordinary proof using [C121](research/claims/C121.md) for conversion. See the readings of [the induction](reviews/sole-powers-induction.md), [observations](reviews/sole-powers-observations.md) and [paper](reviews/sole-powers-paper.md), [A286](research/approaches/A286.md) and [issue 398](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/398) for the release. The condition on smaller indices fails for (y ((y x) y)) y.

[C134](research/claims/C134.md) and [C135](research/claims/C135.md) allow requests to occur at the same index inside a changed parameter. For L(U)=(y U) y the tails may independently be x, y, Lᵖ(x) or Lᵖ(xᵐy) with positive p and m. A shortest path to a prefix or an exceptional constant gives equal inputs the same distance. The [paper](output/pdf/distance.pdf) and [editable source](paper/distance.tex) derive a numerical bound. See the [prefix](reviews/sole-reentry.md), [exception](reviews/sole-distance.md) and [paper](reviews/sole-distance-paper.md) reviews. The tail (y (y x)) y can increase a positive Z subscript. That finite list of symbols does not cover it.

[C136](research/claims/C136.md) proves the abstract numerical and list results in Lean. The concrete interpretation remains ordinary mathematics. See the [formal reading](reviews/frame-bound.md), [combined replay](research/approaches/A293.md) for 1,865 declarations and 126 modules, and [issue 408](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/408) for revision, readback and handoff.

[C137](research/claims/C137.md) now handles the growth in (y (y x)) y and arbitrary additional tails subject to two numerical maxima and the stated syntax tests. A distance to an exceptional constant rules out an early return to the argument. Counting only left choices then recovers the unary index exactly. See the [paper](output/pdf/length.pdf), [LaTeX](paper/length.tex), [constant review](reviews/sole-growth.md), [unary review](reviews/sole-relative.md) and [fresh reading](reviews/sole-length-paper.md). With the maximum growth hidden inside another application the two child lengths can have exactly the required difference. [Page 12](output/pdf/length.pdf#page=12) gives a test where the next child sorts disagree.

[C138](research/claims/C138.md) checks the abstract length comparison in Lean. See the [source review](reviews/relative-length.md), [combined replay](research/approaches/A304.md) of 1,875 declarations in 127 modules and [issue 419](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/419) for the exact integrated revision and public checks. [A298](research/approaches/A298.md) and [A299](research/approaches/A299.md) record limits on selectors and simultaneous expansion. Neither resolves [Q005](research/questions/Q005.md).

[C139](research/claims/C139.md) allows the largest unary rise below arbitrary applications when one chosen tail has only the specified Y record. The [extension](output/pdf/length.pdf#page=14) proves this by descending from a ceiling that depends on a hypothetical proof. The algorithm needs only the separate computable threshold. [C140](research/claims/C140.md) checks the abstract descent in Lean. See the [mathematical](reviews/sole-ceiling.md), [source](reviews/proof-descent.md) and [paper](reviews/sole-ceiling-paper.md) readings and the [clean replay](research/approaches/A312.md) for 1,882 declarations in 128 modules. [Issue 427](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/427) records the exact integrated revision and checks.

[C141](research/claims/C141.md) uses the same descent for constants at M=0. [Appendix D](output/pdf/length.pdf#page=18) permits different Y records in the chosen tail and covers V₃=(x y) ((y (y x)) y) at d=3. See the [separate reading](reviews/sole-column.md). Adding V₄=(x y) x permits two different constants to introduce the same higher one. The one-index preservation argument then fails. This is a limit of the proof. The general [one-letter question](research/questions/Q005.md) stays open.

[C142](research/claims/C142.md) uses separate bounds for the two kinds of constant. Both test cases from [issue 430](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/430) satisfy the new conditions. [Theorem 13](output/pdf/length.pdf#page=20) gives the ordinary proof. [C143](research/claims/C143.md) weakens the endpoint condition of the formal induction. The [combined check](research/approaches/A323.md) covers 1,884 declarations across 128 modules. See the [order review](reviews/sole-column-order.md), [independent reconstruction](reviews/sole-order-paper.md), [source review](reviews/sole-missing-index.md) and [issue 438](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/438) for the integration SHA and public checks. The proof does not cover a positive tie of the two increases. See [A320](research/approaches/A320.md). The unrestricted one-letter question stays open.

[C144](research/claims/C144.md) decides each fixed P x y = x (y x x V₃ … V_d) with d≥3, no x x or y y subtree in the tails, and some occurrence of (y^u x) y with u≥2. It covers the tie in [A320](research/approaches/A320.md). The two integers used for the search depend on P. See the [paper](output/pdf/retention.pdf), [LaTeX](paper/retention.tex), [restriction review](reviews/sole-retention.md), [inert constant review](reviews/sole-inert.md) and [independent reconstruction](reviews/sole-retention-paper.md). The [uniform tie question](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) remains distinct from [Q005](research/questions/Q005.md).

[C145](research/claims/C145.md) checks existence of the integers and the abstract restriction lemma. The actual comparison tree and algorithm are ordinary mathematics. See the [formal review](reviews/sole-retention-lean.md), [fresh replay](research/approaches/A332.md) for 1,894 named declarations and 129 modules and [issue 447](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/447) for the paused handoff.

[Issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) tracks the goal. The integrator retains [issue 253](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/253) for one-sided expansion. [Issue 264](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/264) records the release revision, checks and handoff for [A152](research/approaches/A152.md). [Issue 272](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/272) records the subsequent reviews and publication of the weight arguments.

[Working paper](output/pdf/sole.pdf) · [LaTeX](paper/sole.tex) · [Lean](formal/FrontierResearch/SoleSiteDecide.lean#L73) · [Paper reading](reviews/site-paper.md) · [Formal reading](reviews/site-formal.md)

## The earlier solution

**TLCA 7 has a negative answer.** [C064](research/claims/C064.md) records the [original answer](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/b581a0f36837becabb8639b8bfe942ceb205b2b9/output/pdf/tlca7.pdf). The [stronger theorem](research/claims/C066.md) fixes all three binary letters and one comparison word. The [same sequence](research/claims/C076.md) has a universal computably enumerable equality relation and three complete tests at all heights. The [two-letter answer](research/questions/Q004.md) uses a different encoding.

[Three-letter paper](output/pdf/three.pdf) · [Machine source check](notes/2026-12-13-fixed-sources.md) · [Blind reconstruction](reviews/all-paper.md) · [Formal review](reviews/all-formal.md) · [Kernel replay](results/all-check.json)

## Strengthenings

* [C065](research/claims/C065.md) gives the fixed comparison per program. [A076](research/approaches/A076.md) proves the smaller base, the fixed multiplier 1441 and the linear row bound. [C067](research/claims/C067.md) isolates arithmetic and equality by orbit intersection. [C069](research/claims/C069.md) checks positive witnesses for all mixed inputs.
* [C068](research/claims/C068.md) gives a computable reduction of each enumerable equivalence relation to one fixed sequence. [A080](research/approaches/A080.md) verifies the transfer in Lean assuming a local return condition. The earlier uniform construction on canonical indices is an ordinary mathematical argument. C076 supplies a checked program for a given graph recognizer.
* [A081](research/approaches/A081.md) records fresh checks of 673 declarations across 50 modules. The verification and reviews are internal. No priority claim is made.

[C070](research/claims/C070.md) decides equality for all trees over T and the composite D T. It excludes a standalone D. [A087](research/approaches/A087.md) records the [clean replay](results/data-check.json) of 699 declarations in 51 modules.

[C071](research/claims/C071.md) gives a literal program for all two-counter programs. [C072](research/claims/C072.md) proves all three raw lower bounds and excludes a recognizer for each complement. [C073](research/claims/C073.md) includes recognition on the selected heights. All reductions have verified two-counter outputs. [A095](research/approaches/A095.md) records the [clean replay of 889 declarations in 65 modules](results/universal-check.json), the [paper review](reviews/diagonal-paper.md) and the [source review](reviews/universal-formal.md).

[C074](research/claims/C074.md) supplies the missing two-counter recognizers on every height. [C075](research/claims/C075.md) embeds the orbits of each total two-counter function in one fixed sequence. [C076](research/claims/C076.md) uses two entry addresses in one physical machine. The same three letters give all three complete tests and a universal equivalence relation. [C083](research/claims/C083.md) now supplies the translation for a given binary graph recognizer. Other machine conventions and canonical external indices remain separate. [A108](research/approaches/A108.md) records the clean source check of 1,138 declarations in 80 modules.

[C077](research/claims/C077.md) rules out replacing the third letter with any convertible T,D word. [C078](research/claims/C078.md) proves this even for the closed loop and any of its calls. These are [limits on expression](reviews/multiplicity.md). The pair in [C081](research/claims/C081.md) still satisfies that obstruction. It changes the form of every recursive call.

[Publication review](reviews/publication.md) · [Branch inventory](results/branch-review.json) · [Earlier results and failed approaches](notes/README.md#guide-to-earlier-work)

## Research history

The entries below describe earlier attempts. C064 supersedes the earlier open status for the combined word problem. [C019](research/claims/C019.md) gives an exact four-rule proof criterion for **all** inputs. [The proof](notes/2026-12-13-extensional.md) and [review](reviews/extensional.md) cover arbitrary conversion below binders. A fair search finds proofs of equality. By C064 it cannot decide every input. [Issue 62](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/62) records this distinction.

[The four-page counterexample](output/pdf/counter.pdf) has a [blind reconstruction](reviews/counter-paper.md), a [formal audit](reviews/counter-formal.md) and a [clean kernel replay](results/counter-check.json) covering 341 declarations in 30 modules. [C055](research/claims/C055.md) gives the precise formal statement.

[C054](research/claims/C054.md) answers [Q002](research/questions/Q002.md) and [Q003](research/questions/Q003.md) negatively. Two fixed unequal closed words defeat **every** finite bottom-up failure table. The [argument](notes/2026-12-13-counter.md) also covers the three-name variant. The general undecidability proof uses a different construction.

The [four-page paper](output/pdf/head.pdf) and [Lean equivalence](formal/FrontierResearch/Traces.lean) give the result. The [blind reader](reviews/head-paper.md) and [definition reviewer](reviews/traces.md) checked the argument separately. [Fresh replay of f5ca2e0](results/traces-check.json) passed all 64 exact axiom checks, kernel replay of nine modules, 35 tooling tests and six experiments. See [issue 65](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/65) for integration.

[C020](research/claims/C020.md) computes which inequalities a fixed finite state table certifies. [Q001](research/questions/Q001.md) is resolved negatively. For C x y = x (x y) and K x y = x, no such table can certify C K unequal to K K. The [proof](notes/2026-12-13-states.md#5-two-closed-words-refute-coverage) forces every descending pair of positive variable indices. See [the two readings](reviews/states.md) and [issue 69](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/69).

[C021](research/claims/C021.md) proves the obstruction in [Lean](formal/FrontierResearch/Colors.lean). Even the full index on the right cannot compensate for a fixed finite state on the left. This is a limitation of the proposed failure relations. [Independent formal reading](reviews/colors.md) and [issue 73](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/73) cover its scope.

[E007](experiments/records/E007.md) checks the [verifier](experiments/states/README.md). A ten-state table certifies every pair in the growing example on page 4 of the paper. The recursive tests include cases with and without a common step count. A second implementation checked the negative conditions and all 60,462 candidate relations on 196 small tables. These are finite checks, with [issue 72](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/72) tracking verification.

[Clean verification of e251181](results/states-check.json) passed 35 tooling tests, all seven experiments, 69 exact axiom audits and kernel replay for ten modules. The [second proposal](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/75) allows a bounded list of actual variable names to travel through applications.

[C022](research/claims/C022.md) verifies a program that carries shared variable names in its states. One slot is enough for C K versus K K. This repairs the specific failure of Q001. [Q002](research/questions/Q002.md) asked whether such programs cover all unequal pairs. C054 rules this out. See [the proof](notes/2026-12-13-names.md), [review](reviews/names.md) and [issue 75](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/75).

[C023](research/claims/C023.md) proves that all comparison paths stay bounded in size if the two translations have bounded sizes among all their β reducts. The comparison then terminates after joint renaming. This includes some cycles. See [the bound](notes/2026-12-13-bounded-reducts.md) and [review](reviews/bounded-reducts.md).

[E008](experiments/records/E008.md) checks six programs, including the one-slot repair for C K against K K. A second checker used actual word witnesses and matched every one of 13,169 concrete pairs. See [issue 80](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/80) for the test scope.

[C024](research/claims/C024.md) proves that each ready subword of every comparison branch can weakly reduce to use at most one distinct variable. The [sharper cut](notes/2026-12-13-ready.md#3-a-sharper-cut-on-a-run-without-splitting) locates that name for a run without splits. The theorem does not bound names at unready applications. See [the reading](reviews/ready.md) and [issue 81](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/81).

[C025](research/claims/C025.md) proves the full branch bound in [Lean](formal/FrontierResearch/ReadyBound.lean), including every variable renaming. [Open weak confluence](formal/FrontierResearch/WeakOpen.lean) joins competing reductions. [Independent audit](reviews/ready-formal.md) and [issue 84](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/84) cover the definitions and controls. The extra unsplit conclusion remains an ordinary proof.

[Clean verification of ec5f9d1](results/names-check.json) passed all eight experiments, 35 tooling tests, 84 exact axiom audits and kernel replay of 12 modules. All 228 source hashes and every experiment output matched. The [second proposal](research/questions/Q002.md) includes unready applications that never return to a ready head.

[C026](research/claims/C026.md) strengthens the bound. After one weak reduction sequence, one name suffices simultaneously for all ready subwords in every later weak reduct. [The counterexample](notes/2026-12-13-common-name.md) shows why the initial reduction matters. See [the ordinary review](reviews/common-name.md) and [issue 86](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/86).

[C027](research/claims/C027.md) verifies the simultaneous statement and its counterexample in [Lean](formal/FrontierResearch/CommonName.lean). The name and initial reduct are chosen before all later weak paths. See [the review](reviews/common-formal.md) and [issue 89](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/89).

[Fresh replay of e91914b](results/common-name-check.json) passed 35 tooling tests, all eight experiments, 95 exact axiom checks and kernel replay of 13 modules. The integrator matched all 237 source hashes and all eight experiment outputs byte for byte.

[C028](research/claims/C028.md) gives two unequal open words that agree whenever any of their three names are identified. No free name occurs in a ready subword of any weak reduct. This answers [issue 88](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/88) for the larger class in the decomposition. The specific example cannot be reached from closed inputs by [C036](research/claims/C036.md).

[C029](research/claims/C029.md) combines two arbitrary βη comparisons into one disjunction. Closed inputs give a closed pair. Iteration defeats every fixed bound on the number of replacement names in the larger open class. See [the proof](notes/2026-12-13-collision.md), [the review](reviews/collision.md) and [issue 92](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/92).

[C030](research/claims/C030.md) proves disjunction for every pair of mixed equalities in [Lean](formal/FrontierResearch/Disjoin.lean). The [review](reviews/disjoin.md) checks the exact βη semantics and both shifts. The output is a pair of original closed inputs whenever all four given words are closed.

[C031](research/claims/C031.md) proves in [Lean](formal/FrontierResearch/Collisions.lean) that no fixed finite set of replacement names detects every inequality even when every ready occurrence stays closed. The [audit](reviews/collisions-formal.md) covers the quantifier order. Each bound gets its own pair of open words. For positive bounds [C036](research/claims/C036.md) rules out reaching these particular words.

[Clean verification of 5214f84](results/collisions-check.json) passed all eight experiments, 35 tooling tests, 121 exact axiom checks and kernel replay for 16 modules. All 255 tracked source hashes and the eight saved experiment outputs matched. See [issue 95](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/95) for integration.

The [disjunction paper](output/pdf/disjoin.pdf) gives the closed theorem, the two shifts and the limit of any fixed range of replacement names in four pages. The [blind reading](reviews/disjoin-paper.md) prompted an explicit example showing why the ready-subword assertion is only for the words before substitution.

[C032](research/claims/C032.md) bounds variable names in a modified proof system for every original input. Keep each old name in turn, merge the rest and introduce a fresh variable. All three tests are required. The [proof](notes/2026-12-13-three.md) and [reading](reviews/three.md) show why the ready guard and reached domain matter. Word sizes remain unbounded.

[C033](research/claims/C033.md) verifies the three-name criterion in [Lean](formal/FrontierResearch/Three.lean). The [audit](reviews/three-formal.md) covers the exact input type, every premise and the counterexample to unrestricted open soundness. The failure theorem allows any relation on reached words with three names.

[C034](research/claims/C034.md) needs only two variable names when a separate one-word test is allowed. Both words must pass the test with the same choice of name. The [proof](notes/2026-12-13-two.md) and [review](reviews/two.md) include a counterexample if the test is omitted. The new comparison is sound on all open words and complete on the required domain.

[C035](research/claims/C035.md) proves the two-name comparison in [Lean](formal/FrontierResearch/Two.lean). [Erasure](formal/FrontierResearch/Erasure.lean) separately verifies the one-word test. The [audit](reviews/two-formal.md) distinguishes agreement on allowed names from injectivity. The negative criterion still allows unrestricted relations.

[Clean verification of 9b7a6cb](results/two-check.json) passed 170 exact axiom checks, fresh kernel replay of 20 modules, 35 tooling tests and eight experiments. All 278 tracked source hashes and all eight saved experiment outputs matched. The [two-name theorem](formal/FrontierResearch/Two.lean) gives no bound on the sizes of the words in the search.

[C036](research/claims/C036.md) rules out the specific collision examples of C028 and C031 for positive bounds. No single side reached from closed inputs even shares a weak reduct with them. The [ordinary proof](notes/2026-12-13-source.md) uses one common source for the pieces at an application. The [two readings](reviews/source.md) record the repairs and the distinction from arbitrary βη representatives.

[C037](research/claims/C037.md) proves persistence of failure in trees over failed pieces and nonerasing atoms. The [ordinary proof](notes/2026-12-13-marked-orbit.md) eliminates an unbounded search for erasure at the recursive head of C006. As the [review](reviews/marked-orbit.md) notes, an automaton working uniformly on every marked input is impossible even over K and I. Certificates chosen after the input remain possible.

The [four-page two-name paper](output/pdf/two.pdf) gives the exact comparison, the one-name lemma and a worked example. Its [blind reader](reviews/two-paper.md) rechecked the revised proof after asking for a more precise invariant. [Issue 114](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/114) asked if one finite table per input pair suffices to prove failure. C054 gives a negative answer.

[C038](research/claims/C038.md) checks both failure predicates for any fixed finite table on the two names. A missed inequality requires an infinite path of distinct missed judgments. The bounded case of C023 is covered. [Q003](research/questions/Q003.md) fails on two fixed closed words, without invalidating this verifier. See [the review](reviews/two-tables.md).

[C039](research/claims/C039.md) shows exactly when a finite table covers the two recursive comparisons of C006 and C011. One table must cover every required pair of iterates. The [construction](notes/2026-12-13-lift-tables.md) covers a pair of exponentially growing arguments with unbounded lists of extra arguments.

[C040](research/claims/C040.md) reduces synchronized inequality to independent inequality at some positive stride when the update uses only its argument. The same holds for finite certificates. One diagonal update admits examples with any prime as minimum stride and as a lower bound on states. See [the proof](notes/2026-12-13-stride.md).

[C041](research/claims/C041.md) compares two calls of one recursive binary atom with arbitrary output trees. With at least one output, equality requires the same number of updates, equal resulting states and agreement at every earlier output. With no outputs the counts can differ. See [the proof](notes/2026-12-13-history.md) and [the independent reconstruction](reviews/history.md).

[C042](research/claims/C042.md) verifies the [empty](formal/FrontierResearch/Orbit.lean) and [nonempty](formal/FrontierResearch/History.lean) cases in Lean. The input arguments are arbitrary mixed words. The [review](reviews/history-formal.md) checks the reversed list convention, the exception where a partial root equals a call and the controls.

[Fresh reproduction of 9ad7bd4](results/history-check.json) passed 35 tooling tests, all eight experiments, 195 exact axiom checks and kernel replay of 22 modules. All 313 source checksums and all eight saved experiment outputs matched. Run `python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-7-history-replay` with an unused output path.

[C043](research/claims/C043.md) gives a decision algorithm for all closed application trees over Pₘ x y = (x x) Dᵐ(y) x, where D(t) = t t and each leaf may have any index m ≥ 0. [The proof](notes/2026-12-13-tagged.md) recovers words from their self-applications and descends the original input trees. [The review](reviews/tagged.md) covers the mixed cases. This excludes erasing and other proper atoms.

[C044](research/claims/C044.md) proves in Lean that [the executable comparator](formal/FrontierResearch/DecideTagged.lean#L128) decides unrestricted βη on this binary family. [The static review](reviews/tagged-formal.md) checks the grammar, list convention and termination. [A051](research/approaches/A051.md) includes a separate executable check on 221,841 small pairs.

[Clean replay of 3f04e84](results/tagged-check.json) passed 35 tooling tests, all eight experiments, 249 exact axiom reports and kernel replay for 26 modules. All 325 tracked source hashes and eight saved outputs matched. The complete audit built the previously missing Origins module. Reproduce with `python3.12 scripts/reproduce.py --formal --output /tmp/TLCA-7-tagged-replay` using an unused output path.

The [four-page paper on the mixed binary family](output/pdf/tagged.pdf) proves C043 from C019. [Two readings](reviews/tagged-paper.md) checked the distinction between subtracting an exponent and making a recursive call. The [proof in Lean](formal/FrontierResearch/DecideTagged.lean) supplies the executable test.

[C045](research/claims/C045.md) permits all binary atoms P_A x y = (x x) A(y) x with A any unary application tree. Every common outer shape cancels on this larger family. [The proof](notes/2026-12-13-shape-recovery.md) uses smaller subproofs instead of smaller expressions. [The review](reviews/shape-recovery.md) checks the bare case. This is an ordinary proof.

[C046](research/claims/C046.md) reduces the arbitrary-update family to one algorithm that takes a single atom and two trees over it. The [proof](notes/2026-12-13-shape-reduction.md) shows that two non-bare words generating a common value must be related by a unary tree. The [review](reviews/shape-reduction.md) records a corrected ambiguity about recovering the whole partial.

[C047](research/claims/C047.md) decides full conversion for all mixtures of P_A x y = (x x) A(y) x. This [ordinary proof](notes/2026-12-13-shape-decision.md) needs only Sections 1 to 3 of C046. It bounds a finite set of pairs and shows why a cycle proves inequality. The [reader](reviews/shape-decision.md) checked both implications. The Lean decision procedure C044 still uses only diagonal powers.

[E009](experiments/records/E009.md) compares 260,650 ordered pairs in two bounded corpora. A [separate interpreter](experiments/shapes/check_shapes.py) found common reducts within two steps per side for all 704 positive answers from the [graph comparator](experiments/shapes/compare.py). A separate four-vertex graph exercises cycle detection. The [clean checkout](results/shapes-check.json) passed 35 tooling tests and all nine experiments. The formal sources are unchanged since the [249-declaration replay](results/tagged-check.json).

[C048](research/claims/C048.md) gives a [complete weak normalization table](notes/2026-12-13-stack-domain.md) for one binary atom using both variables. Failure implies no βη normal form. The converse fails even at P P for P x y = (x x) y. The [reader](reviews/stack-domain.md) requested a strict substitution proof, now included.

[C049](research/claims/C049.md) decides βη normalizability for a word over any one binary atom using both arguments. A [right comb](notes/2026-12-13-stack-normal.md#41-a-right-comb-where-the-second-prefix-fails) works at its first prefix and fails at the second. The [independent reading](reviews/stack-normal.md) checked the proof and the compressed tests. If both inputs diverge, this does not compare them.

[C050](research/claims/C050.md) reduces βη normalizability with arbitrary nonerasing mixtures to a test of weak normalization of a product of two closed stacks. The [proof](notes/2026-12-13-normal-reduction.md) removes the need for an open-word oracle. The [review](reviews/normal-reduction.md) also records why erasure breaks this method. The required closed test remains open.

[E010](experiments/records/E010.md) checks the [single-atom implementation](experiments/stack_normal/README.md) against direct reduction on 4,536 closed inputs and 9,396 additional weak products. All conclusive results agreed. Direct β contraction left 1,003 of the closed inputs inconclusive.

[Clean checkout be71576](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/be71576aceb9ff4838aec9d0db9be55b6ac6106d) passed 35 tooling tests and all ten experiments. The integrator matched 365 source hashes and every result byte for byte against the [receipt](results/stack-normal-check.json). Formal status in this run is NOT_RUN. The Lean tree is identical to the earlier [249-declaration replay](results/tagged-check.json). C048 through C050 are ordinary arguments.

[C051](research/claims/C051.md) proves that the second prefix is the last possible first failure of βη normalization for a stack over one nonerasing binary atom. The bound is sharp. See [review 151](reviews/threshold.md).

[C052](research/claims/C052.md) gives four states for weak and βη normalization over a single nonerasing binary atom. Two fixed nonerasing atoms suffice to defeat every such uniform finite test. [Issue 149](reviews/mixed-sign.md) also refutes two extensions of the open stopping test to closed stacks.

[C053](research/claims/C053.md) decides conversion of two products of reversal stacks using one integer per product. The [formal proof](formal/FrontierResearch/Balance.lean) includes the divergent case. [Review 156](reviews/balance.md) checks the separate finite-state impossibilities too.

The [independent review of C054](reviews/counter.md) checks the forward head steps and backward weak reachability needed for one fixed class obstruction. No transfer of states across a reduction is assumed.

[C055](research/claims/C055.md) formalizes the [fixed pair](formal/FrontierResearch/Counter.lean), [nonseparability and all three consequences](formal/FrontierResearch/CounterTables.lean). [Review 159](reviews/counter-formal.md) distinguishes the ordinary reductions to the column condition from the Lean statements.

[Fresh verification of 1494b99](results/counter-check.json) passed using Python 3.12.5 and Lean 4.33.1. The combined check for C053 and C055 matched 390 tracked file hashes and all ten experiment outputs byte for byte. It passed 35 tooling tests, audited 341 exact axiom sets and replayed all 30 listed modules with the kernel checker.

The [four-page argument](output/pdf/counter.pdf) uses a direct closure proof under binders. [Related work](sources/bibliography.md#finite-separation-and-proof-by-tree-automata) separates regular nonseparability from the use of automata to witness nontermination.

[C056](research/claims/C056.md) gives a restricted comparison by keeping one unbounded count. The [review](reviews/drift.md) also records the failed two-block extension. This is separate from the exact mixed question.

[C057](research/claims/C057.md) gives an explicit binary word changing six prefixes into seven, with the output base selected by the residue. The [bounded search](research/approaches/A066.md) only motivated the unbounded proof.

[C058](research/claims/C058.md) gives a table compiler using application of the same argument alone. [Section 6](notes/2026-12-13-six.md#6-explicit-bound-for-the-formal-implementation) supplies all bounds for the version used in Lean.

[C059](research/claims/C059.md) records the original argument by [a reduction from two-counter halting](notes/2026-12-13-cm2.md). The three letters use both arguments. The [source audit](sources/bibliography.md#the-source-problem-and-arithmetic-precedents) identifies the external undecidability result. See C063 for the verified reduction and C064 for the conclusion after review.

[C060](research/claims/C060.md) verifies the full stack recurrence and injectivity by two open tests. The [formal account](reviews/towers.md) separates directed paths from unrestricted equality.

[C061](research/claims/C061.md) proves both the orbit bound and the equivalence with the internally clipped machine run. [Review](reviews/machine.md) covers the two bit values, zero tests and branches.

[C062](research/claims/C062.md) gives a total compiler and a directed path at every sufficiently large height. The [gate checks](reviews/gates.md) include the final subtraction and unused rows.

[C063](research/claims/C063.md) proves the unrestricted equivalence for every machine and starting triple. The [actual statement](reviews/reduction.md) has no side condition. The final undecidability conclusion invokes [Dudenhefner, Theorem 6](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).

[A074](research/approaches/A074.md) verifies all 575 axiom reports, kernel replay of 43 modules, 35 tooling tests and ten experiments. See the [receipt](results/resolution-check.json), [formal reading](reviews/resolution-formal.md) and [source review](reviews/resolution-sources.md).

The [paper on erasing binary atoms](output/pdf/erasing.pdf) gives an ordinary proof for mixtures of unary atoms and binary atoms omitting one argument. [Independent reading](reviews/eraser-paper.md) and [integration](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/14) record review and revisions.

The [three-page note](output/pdf/unary.pdf) gives a decision procedure for all unary words, a known control. [C001](research/claims/C001.md) now proves the full unary comparison in Lean using [general βη Church-Rosser](formal/FrontierResearch/ChurchRosser.lean). The mixed specialization is a common-reduct criterion. It gives no termination test for arbitrary pairs. See [review](reviews/church-rosser.md) and [integration](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/28).

- [Exact question](research/problem.md) and [source audit](sources/bibliography.md). The larger HOT language permits constants in bodies.
- [Lean definitions](formal/FrontierResearch/Lambda.lean) include all mixed inputs. K I is a weak normal form that still consumes an argument. The unary procedure cannot simply freeze such expressions.
- [Clean run of 60756ea](results/nonlinear-check.json) passed 35 tooling tests, 44 Lean axiom audits, kernel replay and four finite experiments. [A018](research/approaches/A018.md) proves the nonlinear case of the identity lemma for C015. See [review](reviews/nonlinear.md) and [integration](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/48). The remaining numeral argument is outside Lean.
- [Clean run of 59c1f99](results/church-rosser-check.json) passed all 33 named axiom audits, kernel replay and all three finite experiments. The Lean result concerns the unary comparison and the general conversion criterion. The Python fragments have no Lean verification.
- [First clean proof run](results/unary-check.json) at [2243878](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/224387892de893f0c1d108e8d7ad947c313a50e5) passed 35 tests, 16 exact axiom checks and kernel replay. No registered experiments ran.
- [Plan](research/PLAN.md) and [index](research/INDEX.md). The iteration route eventually led to the machine encoding in C061.

[Issue 2](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/2) tracks integration from 3c16b2f. See its latest comment for the integrated SHA and release of shared paths.

## Mixed weak reductions

[C002](research/claims/C002.md) proves a terminal atom restriction for arbitrary mixtures, including erasure and duplication. [Clean replay](results/origins-check.json) of fe02425 passed all 22 named audits. This restricts weak extraction of constants. This restriction alone does not decide βη equality. [Issue 5](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/5) records integration and ownership. [Issue 7](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/7) tests a βη version for projections.

## One generator

[C003](research/claims/C003.md) gives a mathematical argument excluding the simultaneous extraction of K and I from a single word by application, up to βη. The new argument is outside Lean. It leaves multi-input reductions open. [Issue 7](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/7) tracks review and release of paths.

## Constant functions

[C004](research/claims/C004.md) gives a mathematical comparison for the union of all unary heads, K and binary heads ignoring their first argument. It uses finite tables and ground equations. The Lean comparator remains unary. [Issue 9](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/9) tracks integration. The next case is [other erasing heads](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/11).

## Erasers on either side

[C005](research/claims/C005.md) extends the mathematical comparison to simultaneous arbitrary erasers. The [critical case](notes/2026-12-13-erasing.md) includes infinite chains of constants. It is not a formal verification. [Issue 11](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/11) covers the proof and file release. [Issue 13](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/13) covers the finite checks.

**Limit of C005.** Even after contracting trivial η expansions, a partial binary head can retain a live argument. For L x y = x (y y), L t translates to λy.t (y y). This is neither an ignored argument nor just an inert application. A full algorithm must compare all such residuals in arbitrary mixtures, or a reduction must exploit them to simulate an undecidable problem.

[First test of a live argument](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/16). With G = L L, the term G G converts to λy.(G G)(y y). The last variable survives, so the equation for an infinite constant cannot simply be reused.

## Finite cross-check

[E001](experiments/records/E001.md) checks the [Python comparator](experiments/erasing/README.md) against 6,094 beta steps and 1,296 comparisons of normal inputs. These are finite controls. [Issue 13](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/13) records the clean checkout and integration.

## A recursive head that uses both arguments

[C006](research/claims/C006.md) characterises equality of P P u and P P v for P x y = x x (B[x,y]). Iterate t ↦ B[P,t] on u and v. Equality holds exactly when the two sequences meet up to βη, possibly at different times. [Review and integration](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/17). C064 shows that in general the comparison is undecidable. [Issue 19](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/19) tests updates using just y on the erasing fragment.

## Unary updates on erasing inputs

[C007](research/claims/C007.md) gives a terminating comparison for P P u and P P v when the update uses y alone and u,v use only unary and erasing heads. For example this handles G G K versus G G I with G = L L. The proof depends on the ordinary eraser argument. [Issue 19](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/19) records integration. A separate attempt in [issue 16](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/16) allows Lark inside the data.

## Lark at arbitrary depth

[C008](research/claims/C008.md) proposes a decision procedure when L x y = x (y y) can occur anywhere together with all unary and erasing binary atoms. The [argument](notes/2026-12-13-lark.md) extends the eraser tables. [Issue 16](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/16) and [issue 21](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/21) track the proof and its reading. This is outside Lean. The earlier G G test is now a special case for a = y y. This procedure covers only the stated heads. See C009 below for the later extension by F x y = y x.

[The executable Lark comparison](experiments/lark/README.md) passed [E002](experiments/records/E002.md) on 10,711 one-step contractions and 484 normal pairs. This is finite evidence for C008. [Issue 22](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/22) records the clean run. The [next test](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/23) places the new argument in operator position.

## Application reversal

[C009](research/claims/C009.md) proposes a comparison for arbitrary mixtures with F x y = y x and Lark. It replaces the previous lookup with an induction on the number of V wrappers and the leading constant depth. For b x = x x x and w = λy.y (λz.b), w w reduces to b. Thus b w may call itself. The [argument](notes/2026-12-13-flip.md) handles this cycle by an inert equation. See [review](reviews/flip.md) and [issue 23](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/23). This is a mathematical proof candidate. The procedure does not cover arbitrary two-variable bodies.

[E003](experiments/records/E003.md) exercises the [stack comparator](experiments/flip/README.md). The direct lambda check covers 16,352 contractions and 961 normal pairs. The table check covers 5,120 stack entries and shares operations with the implementation. These are finite tests. [Issue 27](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/27) records clean verification.

## A limit on decoding

[C010](research/claims/C010.md) bounds the number of different free variables that can appear at the head of an output. Even arbitrary lambda tests of one stored word cannot expose both a and b if only that word mentions them. For example, a uniform pair with both projections would violate this bound. See the [proof](notes/2026-12-13-routing.md), [review](reviews/routing.md) and [issue 30](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/30). This is an ordinary argument for all mixed atoms. A machine simulation on a restricted set of closed configurations remains possible.

## Equality at a common step

[C011](research/claims/C011.md) counts recursive updates by leaving one extra argument after each step. The [proof](notes/2026-12-13-sync.md) works for any body B over x,y. For example, the sequences K, K K, K, ... and K K, K, K K, ... meet at different times but never at the same time. The new comparison separates them. See [review](reviews/sync.md) and [issue 32](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/32). C063 uses a different construction, with independent times.

## Every binary occurrence has a first argument

[C012](research/claims/C012.md) gives a comparison for G ::= U | G G | B G. All proper unary and binary bodies are allowed. For example W Ω with W x y = x y y and Ω = M M is included, while W W is outside. The [argument](notes/2026-12-13-closed-binders.md) allows redexes in unary definitions and tests for an outer η contraction, including a collapse to a divergent term. See the [two readings](reviews/closed-binders.md), [source audit](sources/bibliography.md) and [issue 35](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/35). This remains outside Lean.

[E004](experiments/records/E004.md) checks the [Python comparison](experiments/closed_binders/README.md) on 612 first arguments, 5,441 β steps, 872 η steps and 2,209 normal pairs. It also checks rejection of a bare K. These are finite tests. [Issue 38](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/38) records the clean run.

## Passing K as data

[C013](research/claims/C013.md) extends C012 to application trees on K and G. For instance (W I) K reduces to K K, while Ω K never uses its K. The [proof](notes/2026-12-13-bare-k.md) distinguishes these cases and counts only binders that use their variable. It is conditional on C012. See [review](reviews/bare-k.md) and [issue 39](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/39). This leaves W K and arbitrary binary arguments outside the grammar.

## A limit on transferring Statman's larger language

[C014](research/claims/C014.md) excludes the operation λx y.y H x on an arbitrary input for every fixed closed H, including Statman's false selector. The [proof](notes/2026-12-13-live-input.md) allows H to diverge. It also gives a comparison for two inputs with witnesses that a test can recover their fresh argument exactly. See [review](reviews/live-input.md) and [issue 41](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/41). This does not by itself exclude a successor on closed encodings. See C015 below for the specific numerals in CMU 88-33.

## Which closed numerals can be represented?

[C015](research/claims/C015.md) proposes that the [Barendregt numerals in CMU 88-33](sources/bibliography.md) admit a proper mixed representation exactly at zero and one. This would rule out the particular closed successor route in [issue 43](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/43). The argument covers every allowed word as a candidate representation. It does not exclude other encodings or settle the word problem.

The [four-page paper](output/pdf/numerals.pdf) gives the example P F for one, the identity lemma and the final two-argument test. The [first reading and response](reviews/numeral-paper.md) record objections to the original draft and the revised proof. Only the [nonlinear terminal case](formal/FrontierResearch/Nonlinear.lean) of the lemma is formally verified. [Issue 46](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/46) tracks the paper.

## Passing repeated arguments as values

[C016](research/claims/C016.md) proposes a comparison when all Wₘ x y = x followed by m copies of y, m ≥ 2, are freely passed alongside K and the expressions of C012. In [the argument](notes/2026-12-13-repeat.md), W₄ W₄ W₄ agrees with itself followed by two W₄ arguments and differs from itself followed by one. See [review](reviews/repeat.md) and [issue 50](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/50). This leaves out freely passing B x y = x (y y) y, among other cases. It is outside Lean.

[E005](experiments/records/E005.md) tests the [executable comparison](experiments/repeat/README.md). The entire one-step table matched direct de Bruijn contraction in 1,260 cases. All 6,561 comparisons on representatives of 81 normal forms passed. Of 3,968 product checks, 152 reached a cutoff on both sides and remain inconclusive. No completeness follows from this corpus. [Issue 53](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/53) records the combined checkout.

## Ground equations on constants

[C018](research/claims/C018.md) extends the closed abstraction method to βη conversion with a finite set of equations on trees of inert constants. For example A = A d and B = B d still distinguish A and B. The [argument](notes/2026-12-13-ground.md) imposes no termination condition on the equations. This is an auxiliary comparison. See the [review](reviews/ground.md) and [issue 57](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/57).

## Square iterates and repeated arguments

[C017](research/claims/C017.md) allows K, all the closed abstraction terms of C012 and all B(n,m) at once. Each B applies its first argument to its second argument squared n times, then to m further copies of the second argument. Here n ≥ 0 and m ≥ 1. The [proof](notes/2026-12-13-transform.md) includes C016 and handles the eight-step cycle in [issue 54](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/54). It uses C018 for different recurrent calls. See the [two readers](reviews/transform.md).

The [single-generator obstruction](research/approaches/A020.md) shows that the protected tower representation alone cannot handle arbitrary binary atoms. C064 resolves the unrestricted problem by a separate construction. These arguments are outside Lean.

[E006](experiments/records/E006.md) checks the [comparison code](experiments/transform/README.md) against direct de Bruijn reductions. All single steps matched for 4,180 listed cases. Of 16,360 product checks, 15,000 reached matching normal forms and 415 more shared a reduct. The other 945 were inconclusive. See [issue 61](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/61) for verification. Finite tests do not establish the comparison theorem.
