# Research plan

[The combined problem is undecidable](claims/C064.md). This plan preserves the questions, rejected routes and proof obligations in order. The final section records the outcome.

## Publication requirement

Every current paper and every future revision must have editable LaTeX in [paper](../paper), all required local inputs, and its matching PDF in [output/pdf](../output/pdf) on public main. Keep direct links and build instructions in the [README](../README.md#papers-and-build-instructions). Credit the original authors of prior work and distinguish ordinary arguments, checked declarations, conjectures and remaining gaps. Build from clean sources, inspect all pages and links, then check the public default branch and file contents before reporting publication complete. See [issue 196](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/196). This is repository publication only.

[Issue 249](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/249) applies the conventional article format to all twelve current papers. Use A4, 11pt Latin Modern, 3 cm margins, numbered claims with proofs, references and a separate Lean verification section. Retain each article's complete argument, attribution, links and stable PDF path. [Issue 245](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/245) covers the combined clean build of the two-counter simulation with both two-letter tests. Q005 proceeds separately. Preserve branches, worktrees and files.

## Original routes

13 December 2026 · Codex TLCA-7-scope · base b4b0413 · exploratory outline

1. [A001](approaches/A001.md) checks the original quantifiers against existing results. Stop if an exact solution is verified. Otherwise isolate what each family leaves out.
2. Positive route. For the unary control, first evaluate both children. Applying a unary atom to an atom b creates a tree entirely over b. All redexes b b in that tree have the same expansion. Try contracting the expansion back to a marked leaf, treating the identity separately. Prove a canonical comparison invariant and show every representative reachable. Test M M and λx.x x x applied to itself. Then test where partial binary heads break this invariant. A complete algorithm needs termination and completeness for arbitrary mixtures and conversion under binders.
3. Negative route. Try to recover the constants used in HOT from the two live arguments of a proper head. First test successor and the false selector. An encoding must preserve a uniform data representation under iteration. It must map halting to equality and exclude equality on divergence, including η contractions. Reject a proposed encoding as soon as it needs a literal third leaf or fails either implication.
4. Check definitions independently against the original. Before claiming completeness, ask a fresh reader to reconstruct the argument from the statement and paper. Replay audited Lean in a clean checkout. Separate external results, conjectures and proved restrictions.

No finite cutoff proves a negative answer. Test weak comparison against A and I in [the question](problem.md) before treating it as a decision method.

## 13 December 2026

[A002](approaches/A002.md) completes the unary control. The test fails to generalize by simply freezing partial heads. [A003](approaches/A003.md) rules out recovering distinct bare atoms by weak steps from one generator. Literal atom labels are lost under η. Next test whether one generator can give both projections under βη by applying open inputs. Even a negative result leaves other encodings and the decision route open.

[A004](approaches/A004.md) tests a single generator producing K and I. The observation replaces literal labels by a fresh variable and uses head normalization. Next compare the separate [constant-function route](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/9) with the unrestricted target.

[A005](approaches/A005.md) reduces unary shapes with constant functions to finite ground congruence. The critical next case is a binary atom that ignores its second argument but duplicates the first. An unresolved equation can now start with a binder, as in D D = C(D D) when D x y = x x. [Issue 11](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/11) tests how to represent these values.

[A006](approaches/A006.md) classifies both kinds of erasure. Test the table independently by direct contractions. For the general problem, isolate what happens when an applied binary head has a live last variable. The constant-depth proof depends on erasing that variable.

[Issue 16](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/16) isolates Lark mixed with erasing heads. Treat the known single-head theorem as a control. For a basis containing L, L L translates to λx y.(x x)(y y). If G = L L then G G converts to λy.(G G)(y y). This is a concrete test for an extension with a live last argument.

[A007](approaches/A007.md) reduces the G G test to comparing two sequences of self-applications. The reverse implication uses all forward βη reductions. Test whether iteration of a unary shape on erasing inputs eventually reaches a finite cycle or a tree of inert pairs. In the latter case, one must still recognise equality with finite ground equations. A negative solution via A007 would need a different update encoding an independent undecidable computation.

[A008](approaches/A008.md) compares unary updates on erasing inputs by using the actual tree of unmatched constructors after the finite table ends. This proof uses the same update on both sides. For arbitrary nesting of Lark, test a different approach by retaining pending squarings under lambdas and equations for their recursive calls.

[A009](approaches/A009.md) permits Lark at arbitrary depth. Its finite comparison records observations of the diagonal map v ↦ [v,v]. Test [the incoming argument as operator](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/23) next. With F x y = y x, F t takes a new argument u and applies u to t. The argument can now reactivate a stored expression. A general solution must address unrestricted two-variable trees.

[A010](approaches/A010.md) uses one missing entry at a time on stacks of constant and reversing functions. A repeated argument along a left spine, as in x y ↦ x y y, can give a second application after that entry is resumed. Test how much information is needed to describe those residuals. Keep the goal of unrestricted mixed inputs.

[A011](approaches/A011.md) proves the Church-Rosser bridge in Lean for every term. A full positive solution can now work entirely with common forward reducts, provided it accounts for every contraction below binders, proves termination and decides both positive and negative instances. The original unary proof has no remaining external confluence dependency.

[A012](approaches/A012.md) rules out storing two independent free variables in one mixed word for later separate observation. For a negative result, test updates of closed data that never require these two projections. In particular revisit [A007](approaches/A007.md) with an extra application that records the number of steps. Check equality after the same number of iterations on both sides, including contractions below binders.

[A013](approaches/A013.md) characterizes equality after a common number of updates. The sequence t, t t, (t t)(t t), … is an immediate test. Before proposing a simulation, check whether the representation stays in a class with a finite comparison. [Issue 35](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/35) tests arbitrary binary bodies when each occurrence has a first argument in the input.

[A014](approaches/A014.md) uses the finite set of names for closed abstractions. A bare K can generate arbitrarily many constant binders. [Issue 39](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/39) tests whether a K at the end of a stack can be separated from a K held as data behind a function that can never reduce to an abstraction. The distinction must survive full βη reduction.

[A015](approaches/A015.md) permits bare K among the outer leaves. The rank proof depends on K adding only an unused binder. A binary B can instead turn an arbitrary closed T into a function λz.b[T,z] using z. A general solution needs to control these new functions or exhibit an undecidable computation with them.

[A016](approaches/A016.md) rules out the literal HOT successor by exact recovery of the previous input. To continue the negative route, test the weaker requirement only at the actual closed numerals of a given encoding. To continue the positive route, account for binary operators that can introduce new nonconstant functions. A proof for either route must cover full conversion.

[A017](approaches/A017.md) uses the identity obtained by applying a numeral to itself. For any other coding, test whether each generator can produce identity by an application tree over that generator alone. If so, the chain lemma supplies a closed abstraction representation for each generator. Under this promise the representations can be found by enumerating finite conversion witnesses and candidate chains. [A014](approaches/A014.md) then compares their application trees. A general algorithm still needs a way to handle generators without this promise.

[A018](approaches/A018.md) verifies the nonlinear terminal case in Lean. To formalize the rest of the identity lemma, prove that a tree over the allowed suffixes still admits such a decomposition after any weak step. Separately justify reaching an unsaturated head when a word converts to I. These steps alone would not settle the mixed decision problem.

[A019](approaches/A019.md) controls arbitrarily many consecutive copies of the new argument. Next try [B x y = x (y y) y as a bare value](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/54). Its call B B B reduces to (B B) (B B) B. The operator B B itself contracts to a closed unary expression. Test whether calls on transformed copies always reduce to a finite collection of closed unary definitions or whether a live binary argument can reappear with unbounded new behaviour. Any extension still needs both directions of the comparison under arbitrary βη steps.

For the proposed B set D = K B and P = λz.(z z) (z z) z. Then P D contracts in one β step to (D D) (D D) D. Each D D takes two β steps to give B. Keep the final D intact and reduce just B B in operator position to P in three β steps, including the contractions under its new binder. The result is exactly P D. The integrator checked all eight steps with [direct substitution](../experiments/closed_binders/check_binders.py). An initial five-step count had grouped each projection and skipped a binder step. Choosing the first available redex throughout would also consume the final D too early. A cycle alone establishes neither inequality nor undecidability.

[A021](approaches/A021.md) supplies arbitrary equations on trees of inert constants for the comparison in A014. Applying it to [issue 54](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/54) still requires a proof that each represented call can be recovered from a common reduct and that its extra arguments are exactly the asserted ones.

[A020](approaches/A020.md) covers all square iterates followed by a nonempty list of copies. It also shows why adding one more tower symbol in the same way cannot cover every binary atom. In particular R = P P for P x y = (x x) (x (y y) y) exposes a binder and retains an active P P in every reduct. Distinct arguments can develop under that binder.

Return to the unrestricted problem. Can full βη comparison be recast exactly as weak equations on open words with the additional rule that agreement on a fresh variable implies equality? Check both directions for arbitrary reduction below binders. Such a characterization would still need a terminating test or a reduction from an undecidable problem. A finite algebra with a total application and exact K cannot separate two words. Indeed x ↦ K x is injective, so on a finite carrier every element would be constant as a function. In the presence of I this forces a singleton.

[A022](approaches/A022.md) reduces the original problem exactly to finite derivability using four rules on words. This supplies a search on all inputs. Even two unary words can require an infinite set of distinct pairs to certify failure in this presentation. An independent attack on the fresh-variable rule also gave a family needing arbitrarily many openings. Test a failure certificate that groups growing sets of pairs and is closed under each possible step, split and opening. A failure of one certificate format would leave open other formats and the undecidability route.

[A023](approaches/A023.md) verifies the exact criterion in Lean, including the semantic failure condition. [Issue 69](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/69) tests whether pairs of states of a finite tree automaton suffice to certify every inequality. Justify the certificate verifier separately from any claim that every unequal input admits such a certificate.

[A024](approaches/A024.md) gives a terminating fixed-table verifier and refutes its coverage on two small projections. The failure requires tracking which variables on the two sides are the same, even under applications. A possible repair lets each state carry a bounded list of actual variable names. Require application to commute with renaming and let the forbidden predicate compare names across the pair. Check the finite test by enumerating patterns of equal names, including a genuinely fresh name at a probe. Then test whether the bound can depend on the input. Refuting this format would still leave other algorithms open.

[A025](approaches/A025.md) verifies that even arbitrary finite labels on just one side of a variable pair fail. First test a repair using shared names on C K versus K K. The next target is a proof for general inequalities or an obstruction involving an unbounded number of names that must survive **simultaneously**. An unbounded index or an unbounded number of successive probes is insufficient. See [issue 75](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/75) for the exact proposed test.

[A026](approaches/A026.md) gives an exact test for a fixed shared-name program. A general argument needs to bound the names retained in a state and the number of states up to renaming. An alternative is a single pair forcing infinitely many tags even on closed words. Focus on unbounded head computations, since a finite graph after joint renaming already suffices.

[A027](approaches/A027.md) gives an explicit bound for all premise paths under a size promise. [Issue 81](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/81) tests how many previously supplied variables can survive even when sizes grow arbitrarily. A step inside one ready word can hide a variable in its payload. Account for this independently of the two-word split.

[A028](approaches/A028.md) bounds variable names at readiness even after arbitrary child selections. Check if agreement under all assignments of the free names to two variables could force equality for reachable words. The difficulty is a computation which never again reaches a ready head. A proof would need to show that repeated reductions cannot permute different names in an unobservable way. Even such a result would not bound closed trees.

[A029](approaches/A029.md) and [A030](approaches/A030.md) give the formal bound. Next distinguish variable permutations from genuine information loss in a nonterminating head computation. For example, the unrestricted equation R a b c = R b c a can hide a reflection when three variables are assigned only two different names. Either realize this behavior within the restricted syntax or exclude it using the structure of unsaturated binary heads.

[A031](approaches/A031.md) allows one active name per side after suitable reductions. Keep those names separate. Test whether the remaining variables can be mapped to two fresh names in all possible ways without hiding an inequality. This projection question in [issue 88](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/88) concerns full conversion. Even a positive answer would still leave the problem of unbounded closed trees.

[A032](approaches/A032.md) checks that one choice works at every later weak reduct. To transfer information about the other names to full equality, first decide whether a common surrounding term can be cancelled when it never loses its argument entirely. A negative test should include a recursive duplicator as the surrounding term and arguments equal to their own self-applications.

[A033](approaches/A033.md) refutes two-color reflection using two different shifts in a depth-three tree. Test the resulting three-label operation on closed ordered pairs. This would let one comparison stand for a disjunction without free variables.

[A034](approaches/A034.md) supplies finite disjunction with only five fixed atoms beyond the original inputs. A negative solution would need to generate an unbounded family of relevant comparisons from finite data and exclude accidental conversions on diverging computations. A positive approach cannot simply identify the less active variables in all auxiliary open trees.

[A035](approaches/A035.md) proves disjunction uniformly for closed and open inputs. Check whether the counterexamples obtained by combining many tests remain in the larger class of open words, even through every later weak reduction.

[A036](approaches/A036.md) gives the whole family of open counterexamples. Track the origin of the closed generators in such a tree. Can two independent recursive heads occur as pieces after the terminal stacks have been removed from a single closed input? The obstruction uses two heads with different behavior.

[A037](approaches/A037.md) explains the collision construction. [Issue 100](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/100) tests a different use of renaming, restricted to times when one side is ready. This avoids assuming that arbitrary open terms can always be tested with a fixed set of names.

[A038](approaches/A038.md) removes unbounded variable names from the proof search by requiring three premises only at a ready side. The corresponding finite-table question differs from Q002. [C054](claims/C054.md) answers both negatively.

[A039](approaches/A039.md) checks the guard and every permitted variable label. A further approach separates the task of proving an old variable irrelevant from the task of comparing the words after that variable has been merged. See [issue 104](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/104).

[A040](approaches/A040.md) reduces the alphabet to two variable names at the cost of a separate erasure judgment. Determine whether it suffices to track the arguments that can erase a variable. An exact rule for a divergent self-application would test how much this simplifies failure search.

[A041](approaches/A041.md) verifies the two-name criterion including the extra negative predicate. A general positive solution still needs to show how to represent failures for arbitrary trees. Analyze the roles of erasing heads, repeated variables and distinct surviving sources before proposing a finite bound.

[A042](approaches/A042.md) excludes the actual collision family by tracking a single source for both children at a time. Test how that restriction affects repeated erasure and unequal comparisons at a recursive head. A new collision example would need to avoid the incompatible tails.

[A043](approaches/A043.md) separates erasure at a recursive head from equality of two calls. A failure certificate for the two-name system may still depend on both input trees. Check whether a single closed inequality can require infinitely many different states.

[A044](approaches/A044.md) explains why two names suffice. Test a fixed finite table against the exact one-word and comparison rules, including a readiness test on either side. Then ask if such tables cover every unequal closed pair.

[Q003](questions/Q003.md) asked for finite certificates for the rules of C035. [C054](claims/C054.md) gives a counterexample to all finite tables. [C038](claims/C038.md) still verifies any given table.

[C041](claims/C041.md) and [C042](claims/C042.md) isolate a synchronized collision with an entire history of output tests. For a final copy of the head and a diagonal update, test whether diagonal cancellation holds throughout the resulting mixed grammar. If so, compare states directly, tracking the size of the input subtree beneath each power.

[C044](claims/C044.md) removes the common diagonal power by a verified cancellation theorem. If updates are arbitrary trees on the current argument, first try to recover both inputs under a common tree. Then address mismatched outer trees, where even an injective update might not reduce the base sizes.

[C047](claims/C047.md) handles arbitrary unary updates when a final copy of the first argument is present. Without that copy, core comparisons may use different numbers of updates. For a different approach, study exactly when application of stacks of bare binary atoms yields another stack. This gives a concrete way to test uses of a candidate finite state space.

[C048](claims/C048.md) gives the exact weak table for one nonerasing binary atom. [C049](claims/C049.md) also decides normalization below binders for one such atom. For [C050](claims/C050.md) test the closed oracle first on two stacks ending at the same binary atom with different prefixes, then on two distinct terminals. A solution of that oracle alone would still leave equality of two divergent words and erasure.

## Closed products and prefixes

[C051](claims/C051.md) and [C052](claims/C052.md) settle the finite-state question for one nonerasing binary atom. For two letters, unequal lengths can be essential even at equal terminal letters. Do not reject a closed product solely on componentwise comparison of the two lengths along an active path. Test procedures that retain their difference and both suffixes.

## Beyond finite failure tables

[C054](claims/C054.md) closes [Q002](questions/Q002.md) and [Q003](questions/Q003.md). The three-name table has the same obstruction. The earlier successful tests for particular inputs and the positive derivation criteria still hold. Try arbitrary one-variable updates on T, K T and B (K T). Retain an unbounded index for the number of T prefixes. Test whether the index eventually changes by a constant amount or resets, and whether that suffices to compare two orbits.

The one-count grammar in [C056](claims/C056.md) is decidable. Test whether arbitrary closed data can change a count by a variable amount with a finite residue test.

[C059](claims/C059.md) supplies a negative route. Check the computation, machine model, unrestricted conversion, proof presentation and kernel replay in separate records.

[C063](claims/C063.md) discharges the source and target implications. Check the exact proof revision, source fidelity and paper before integrating.

[A074](approaches/A074.md) records the successful replay, source inspection and review of C063. Compare its proof hash with the final branch.

## Outcome for the original question

[C064](claims/C064.md) answers [TLCA 7](problem.md) negatively. [A073](approaches/A073.md) gives the paper and independent reconstruction. [A074](approaches/A074.md) records the source check, Lean review, controls and kernel replay. The unrestricted equality question needs no remaining simulation lemma. Specific decidable subfamilies and the size of the construction are separate questions.

## Stronger questions

13 December 2026. Preserve C064 as the answer to the original question.

1. [A075](approaches/A075.md) and [issue 177](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/177) fix the comparison word per program. Freeze a single universal machine separately. Joint undecidability does not imply a hard fixed slice.
2. State the arithmetic representation and orbit correspondence together. [Issue 178](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/178) checks a smaller base, uniform padding and the proof bounds. Simplify the paper and Lean imports, retaining the original reduction and earlier checks.
3. Give the exact model of computation behind the completeness claim and track what is internal to Lean. [Issue 179](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/179) asks for one fixed sequence representing all enumerable equivalence relations. Check synchronization at intermediate machine states.
4. Test whether two fixed binary letters suffice. A universal iteration on data words with two letters still uses an extra letter for the recursion.

## Checked outcomes and remaining questions

[C065](claims/C065.md) through [C069](claims/C069.md) and [A081](approaches/A081.md) record the fixed comparisons, representation, upper bound and checks. Preserve the [original theorem](claims/C064.md). [C071](claims/C071.md) through [C073](claims/C073.md) supply the fixed interpreter, effective reductions and diagonal argument in the specified two-counter model. [C074](claims/C074.md) adds recognition on every height. [C075](claims/C075.md) supplies exact first returns for the interpreter, and [C076](claims/C076.md) uses the same table for universal equality and three complete tests. The [original uniform construction](../notes/2026-12-13-universal.md) on canonical indices has a different scope.

[A108](approaches/A108.md) tracks [integration and public verification](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/217). Preserve the exact audits, separate formal and ordinary statements, and review changes to the machine or word definitions against both first-return and two-clock arguments.

[C070](claims/C070.md) decides all trees over T and D T. [C077](claims/C077.md) and [C078](claims/C078.md) exclude any expression for this operator or its calls using unrestricted T and D. [Q004](questions/Q004.md) separates that limit from undecidability for two letters. The latter route succeeded by changing the encoding.

## Publication maintenance

[A102](approaches/A102.md) records the first branch inventory. After integrating related work, recheck exact tips, active ownership, open issues, unmerged contributions and links before retiring any branch. Keep the canonical reading link [output/pdf/tlca7.pdf](../output/pdf/tlca7.pdf) and its [editable source](../paper/tlca7.tex). Keep distinct supporting evidence and credit earlier results.

## Two fixed binary letters

13 December 2026 · [Q004](questions/Q004.md) · [issue 221](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/221)

1. [A112](approaches/A112.md) and [A113](approaches/A113.md) record the two failed update tests. [A111](approaches/A111.md) uses the same letter on reversal and on itself. [E011](../experiments/records/E011.md) checks the first contractions only.
2. [A114](approaches/A114.md) and [A121](approaches/A121.md) prove the two bounds for full conversion. [A115](approaches/A115.md), [A116](approaches/A116.md) and [A119](approaches/A119.md) prove the arithmetic and build the circuit without assuming the simulation.
3. [A117](approaches/A117.md) combines the two implications for a fixed target and adjacent indices. Preserve the old three-letter results and the limit of C078. [A118](approaches/A118.md) records the new LaTeX paper. [A120](approaches/A120.md) and [A122](approaches/A122.md) check the argument and formal scope separately.
4. [A123](approaches/A123.md) links replay, rendering, release and public readback. Keep the model distinction explicit. A separate [simulation project](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/235) concerns the external theorem. The pair proof does not settle equality on a single binary letter or the old unrestricted T,D alphabet.

## One fixed binary letter

13 December 2026 · [Q005](questions/Q005.md) · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236). Preserve the two-letter solution and the separate simulation work in issue 235.

Check the ordinary reductions for erasure and normalization. Test a general [comparison method](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/237) and a [single-letter simulation](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/238) independently. For [asynchronous calls](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/239), test rank and finite descent. Retain counterexamples. Separate membership in a decidable subfamily from a solution for every body. Use the publication requirement above, fresh Lean replay and separate reviews before declaring a resolution.

1. [A124](approaches/A124.md) and [A125](approaches/A125.md) show why a normal-form test or direct replacement of both letters is insufficient. [A128](approaches/A128.md) formalizes the second obstruction.
2. [A126](approaches/A126.md) and [A127](approaches/A127.md) establish the ordinary comparison argument. [A129](approaches/A129.md) bounds independent clocks. [A130](approaches/A130.md) and [A131](approaches/A131.md) give the verified decision on unary updates and its review. [A133](approaches/A133.md) and [A134](approaches/A134.md) cover the working paper and its independent reading.
3. [A138](approaches/A138.md) is the released Minsky simulation. [A135](approaches/A135.md) and [A139](approaches/A139.md) check composition with both two-letter tests. [A132](approaches/A132.md) records the combined replay and [A136](approaches/A136.md) covers standalone publication.
4. [A137](approaches/A137.md) tests mixed updates. To extend the finite graph one needs a bound on the partial words generated when both arguments occur in the updated state, or a method that avoids storing them. This would still leave other binary bodies.

The mixed test produced an infinite chain of optional requests between equal inputs. Try cancelling matched partials before expansion, then isolate the case with just one partial operator. A failed bound on a particular graph does not prove undecidability.

5. [A140](approaches/A140.md) proves cancellation on equal final ranks. [A143](approaches/A143.md) checks this local result. [A144](approaches/A144.md) extends the same Lean program to a mixed grammar. [A146](approaches/A146.md) presents both proofs. [A147](approaches/A147.md) and [A148](approaches/A148.md) check the formal and ordinary scopes. [A145](approaches/A145.md) records shared integration.
6. [A141](approaches/A141.md) tests a large partial allowed only as an entire request. Its ordinary argument goes beyond the checked grammar. [A142](approaches/A142.md) separates η from β for bodies duplicating both arguments and rules out naive inverse normalization. Next control the mixed partial that becomes an operator again or seek an undecidable computation without literal replacement.

7. [A149](approaches/A149.md) disproves the unrestricted bare-state exclusion. [A150](approaches/A150.md) proves the growing-prefix family using a bound supplied by the other side. [A151](approaches/A151.md) and [A153](approaches/A153.md) review the paper and Lean sources independently. [A154](approaches/A154.md) updates the article. [A152](approaches/A152.md) records integration.
8. [A155](approaches/A155.md) tests a smaller height bound only at a bare ending. [A156](approaches/A156.md) checks that ordinary argument. When x acts on a tree containing y, substituting x=P can create a large partial from the current state. The first two Lean decisions do not cover all such updates.
9. [A157](approaches/A157.md) considers a change to proof cost that may permit cheaper cancellation. This is provisional. [A158](approaches/A158.md) instead charges a heaviest path and at some calls rejects a class mismatch before taking any further steps. [A159](approaches/A159.md) tests that proof. [C093](claims/C093.md) records the ordinary result.
10. [A161](approaches/A161.md) proves [C094](claims/C094.md) for a literal square inside the argument of x. [A162](approaches/A162.md) checks the two early rejections and [A160](approaches/A160.md) integrates the readings.
11. [A163](approaches/A163.md) and [A166](approaches/A166.md) solve the larger subtree problem with a bound only where the last argument can change. [A165](approaches/A165.md) shows why two steps need not decrease the maximum rank. [A167](approaches/A167.md) and [A170](approaches/A170.md) check the proof. [A168](approaches/A168.md) and [A169](approaches/A169.md) cover publication and verification.
12. [A164](approaches/A164.md) attempted a stream encoding. [A171](approaches/A171.md) instead proves a finite comparison for left-associated bodies and [A173](approaches/A173.md) extends it to compound arguments after the second. [A172](approaches/A172.md) and [A174](approaches/A174.md) record the independent readings. These are separate ordinary results.
13. [A175](approaches/A175.md) permits the large site (P s) (s s) if s is saturated. [A176](approaches/A176.md) checks the proof. [C098](claims/C098.md) records the ordinary decision for four substitution tests.
14. [A177](approaches/A177.md) uses copies of the original call to keep a finite set of states. [A178](approaches/A178.md) checks the argument. [A179](approaches/A179.md) proves the general cost lemma and [A180](approaches/A180.md) checks the Lean theorem. Keep [C099](claims/C099.md) and [C100](claims/C100.md) separate.
15. [A181](approaches/A181.md) supplies a rank limit including a call on a square. [A182](approaches/A182.md) tests it. [A183](approaches/A183.md) distinguishes high stored states from positive advances, [A184](approaches/A184.md) checks the proof and [A185](approaches/A185.md) integrates the two ordinary arguments.
16. [A186](approaches/A186.md) and [A187](approaches/A187.md) address equal final ranks at the last calls. [A188](approaches/A188.md) and [A189](approaches/A189.md) address arbitrary nesting subject to two tests. [A190](approaches/A190.md) formalizes the separation lemma. [A191](approaches/A191.md) gives its formal review. [A192](approaches/A192.md) integrates and verifies the results. [A193](approaches/A193.md) and [A194](approaches/A194.md) present and check the short working paper.
17. [A195](approaches/A195.md) tests a growing sequence of stored arguments against successively smaller subtrees. [A196](approaches/A196.md) checks the special comparison and [A197](approaches/A197.md) integrates the ordinary result. [C106](claims/C106.md) includes the bare failure from the nested-call article.
18. [A198](approaches/A198.md) permits a partial last input by changing the site bounds. [A199](approaches/A199.md) checks the proof. [C107](claims/C107.md) reduces the second test to subtrees (y p) y. This covers (y C(y)) (y y) inside the call.
19. [A200](approaches/A200.md) uses only descent on the opposite word, even when the stored argument contains another growing site. [A201](approaches/A201.md) checks the three exclusions and the return to ordinary pairs. [C108](claims/C108.md) includes finite branching of arbitrary depth.
20. [A202](approaches/A202.md) permits partial values at right squares. [A203](approaches/A203.md) checks the construction. [A205](approaches/A205.md) eliminates the no-double hypothesis and [A206](approaches/A206.md) checks both square positions. [A204](approaches/A204.md) records integration.
21. [A207](approaches/A207.md) proves the conditional comparison for arbitrary y G in Lean. [A208](approaches/A208.md) checks its scope. [A209](approaches/A209.md) records the audit and kernel replay. [A210](approaches/A210.md) and [A211](approaches/A211.md) cover the standalone article and its independent reading.
22. [A212](approaches/A212.md) recovers a smaller left factor at a known last rank. [A213](approaches/A213.md) checks the ordinary proof. [C112](claims/C112.md) reduces the no-predecessor condition to a single comparison. Find a decreasing measure for that comparison, or an obstruction.
23. [A214](approaches/A214.md) reduces every equality for P x y=(x x) (y G) to smaller questions of membership in the image of an update. [A215](approaches/A215.md) checks both implications and the circular example. [C113](claims/C113.md) requires uniformity in the first input a.
24. [A216](approaches/A216.md) proves coincidence with weak convertibility for the recursive family when B is an application containing y. [A217](approaches/A217.md) checks the exception where doubling loses information. [A218](approaches/A218.md) records the further ordinary result and release checks.
25. In [Q005](questions/Q005.md), handle a partial operator distinct from R inside the generated branch. Seek a comparison for arbitrary updates or an undecidability reduction on a fixed binary letter. Keep the existing public URLs, standalone LaTeX sources and matching rebuilt PDFs for every article revision.

26. [A219](approaches/A219.md) and [A222](approaches/A222.md) establish a common finite list of ground equations for true image tests. [A223](approaches/A223.md) and [A224](approaches/A224.md) measure the smallest common height on direct comparisons. Keep the two rules separate. Try to recognize infinite nonrepeating failures in the direct comparison.
27. [A220](approaches/A220.md) checks the two right-headed loop candidates against prior work. [A221](approaches/A221.md) tests the rank calculation on a short spine. [A225](approaches/A225.md) and [A226](approaches/A226.md) separate the divergent examples and decide every pair for x (y x). [A227](approaches/A227.md) checks these results.
28. [A228](approaches/A228.md) and [A229](approaches/A229.md) cover the repeated-argument construction and its independent reading. [A230](approaches/A230.md) integrates the [paper](../output/pdf/copies.pdf), [editable source](../paper/copies.tex) and scope. [A231](approaches/A231.md) checks the earlier Lean interfaces. The finite-value argument remains outside Lean. Keep [Q005](questions/Q005.md) open.

29. [A232](approaches/A232.md) and [A233](approaches/A233.md) allow a mixed tail after two initial copies. For x (y x y), find a finite way to compare products that generate themselves as arguments. Test whether the equations preserve both directions of finite conversion.
30. [A234](approaches/A234.md) and [A235](approaches/A235.md) check the first family of C117 in Lean and review its exact scope. [A236](approaches/A236.md) integrates the common-reduct theorem, replays the entire proof and updates the [verification section](../output/pdf/copies.pdf#page=4). Determining whether a common reduct exists remains separate.
31. [A237](approaches/A237.md) resolves x (y x y) by three constructor equations, even when a parameter changes inside a recursive call. [A238](approaches/A238.md) checks both directions and [A239](approaches/A239.md) integrates [C122](claims/C122.md). Examine the effect of admitting nested arguments under the first family in C117.
32. [A240](approaches/A240.md) admits nested tails by an exact reduction to ground equations. [A241](approaches/A241.md) checks both implications and [A242](approaches/A242.md) integrates [C123](claims/C123.md). Try to decide an individual comparison even when the equations reached by expansion are infinite.
33. [A243](approaches/A243.md) restricts an infinite system at one exit. [A244](approaches/A244.md) checks the argument. [A245](approaches/A245.md) and [A246](approaches/A246.md) formalize and review the lemma. [A247](approaches/A247.md) and [A248](approaches/A248.md) give the paper and its independent reading. [A249](approaches/A249.md) integrates [C124](claims/C124.md) and [C125](claims/C125.md). Try a different cut when several exits occur.
34. [A250](approaches/A250.md) and [A251](approaches/A251.md) move the boundary before a branching definition. [A252](approaches/A252.md) and [A253](approaches/A253.md) use an address for larger jumps. [A254](approaches/A254.md) and [A255](approaches/A255.md) formalize and review the comparison lemma. [A256](approaches/A256.md) integrates [C126](claims/C126.md), [C127](claims/C127.md) and [C128](claims/C128.md). Look for an address to a maximal record after a smaller one.

35. [A257](approaches/A257.md) uses alignment and two cost estimates for arbitrary records. [A258](approaches/A258.md) and [A259](approaches/A259.md) review the proof. [A260](approaches/A260.md) and [A261](approaches/A261.md) extend and check the paper. [A262](approaches/A262.md) integrates [C129](claims/C129.md). Test each excluded subtree against the product calculation before trying to extend the decision.
36. [A263](approaches/A263.md) and [A264](approaches/A264.md) follow a changing argument on the right. [A265](approaches/A265.md) moves the request. [A266](approaches/A266.md) and [A267](approaches/A267.md) treat repeated requests. [A268](approaches/A268.md) and [A269](approaches/A269.md) check address transfer in Lean. [A270](approaches/A270.md) and [A271](approaches/A271.md) give the paper and review. See [A272](approaches/A272.md) for clean replay and [A273](approaches/A273.md) for controls. [A274](approaches/A274.md) integrates [C130](claims/C130.md) and [C131](claims/C131.md). Test a nonleaf inside the repeated argument.
37. [A275](approaches/A275.md) combines changing zero requests with a single exceptional constant. [A276](approaches/A276.md) and [A277](approaches/A277.md) check the restriction and termination. [A278](approaches/A278.md) and [A279](approaches/A279.md) extend and review the article. [A280](approaches/A280.md) integrates [C132](claims/C132.md). Try to separate several exceptional constants when the parameter can grow.
38. [A281](approaches/A281.md) treats independently chosen inner powers. [A282](approaches/A282.md) checks the decrease of indices and the exceptional constants. [A283](approaches/A283.md) tests the observations. [A284](approaches/A284.md) and [A285](approaches/A285.md) present and review the proof. [A286](approaches/A286.md) integrates [C133](claims/C133.md). Seek a method for requests inside their own changed arguments at the same index. Keep [Q005](questions/Q005.md) open until all non-erasing letters are decided or one fixed witness is verified.
39. [A287](approaches/A287.md) and [A288](approaches/A288.md) use a shortest path to a prefix. [A289](approaches/A289.md) and [A290](approaches/A290.md) change the target to an exceptional constant. [A291](approaches/A291.md) through [A293](approaches/A293.md) formalize, review and replay the abstract height and list arguments. [A294](approaches/A294.md) and [A295](approaches/A295.md) present and check the article. [A296](approaches/A296.md) integrates [C134](claims/C134.md), [C135](claims/C135.md) and [C136](claims/C136.md). Test the growing subscript for (y (y x)) y. Keep the general goal [Q005](questions/Q005.md) separate from these restricted results.
40. [A297](approaches/A297.md) recovers an increasing index by counting back to the shared parameter. [A298](approaches/A298.md) and [A299](approaches/A299.md) record limits on decoding and synchronized head steps. [A300](approaches/A300.md) and [A301](approaches/A301.md) challenge the two cutoffs. [A302](approaches/A302.md) through [A304](approaches/A304.md) formalize, review and replay the abstract length argument. [A305](approaches/A305.md) and [A306](approaches/A306.md) give the LaTeX paper, matching PDF and independent reconstruction. [A307](approaches/A307.md) integrates [C137](claims/C137.md) and [C138](claims/C138.md). Test a maximal jump hidden in another application, including exact matches of both child lengths. Preserve the separate search for a decision or a fixed-letter reduction under [Q005](questions/Q005.md).
