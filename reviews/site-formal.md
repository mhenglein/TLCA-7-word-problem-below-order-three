# Independent reading of the site formalization

13 December 2026 · [A167](../research/approaches/A167.md) · [revision c5cb6f1](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/tree/c5cb6f116ec142c5d61a81e356fca10c7096df20/formal/FrontierResearch)

A separate Codex reader inspected the clean source, including all four new modules, with no edits or builds. The integrator records the reader's findings here. The reader accepted the restricted result and found no cost or semantic defect.

* [SoleCancel.input and equality](../formal/FrontierResearch/SoleCancel.lean#L329) translate every closed shape with the same binary letter. Equality is unrestricted βη on the translations. The head calculus is justified by [C019](../research/claims/C019.md).
* [Gate and Clean](../formal/FrontierResearch/SoleSite.lean#L24) test the children for the proper-subtree condition. They exclude x y, y x, (x T) U and (y y) x at every node. The theorem separately requires a nonempty path to leftmost y.
* [Site](../formal/FrontierResearch/SoleSite.lean#L46) uses J=M+b, L=J+b+bJ and the smaller threshold M on partial arguments of calls. The [state induction](../formal/FrontierResearch/SoleSiteEnds.lean#L91) retains that threshold where needed. The [domain](../formal/FrontierResearch/SoleSiteDecide.lean#L41) uses the clock 4L+2b+ℓ and height L plus b times the clock.
* [Cert](../formal/FrontierResearch/SoleSiteGraph.lean#L17) permits direct evidence or equality of doubles. In [certified](../formal/FrontierResearch/SoleSiteGraph.lean#L115), equal ranks follow for the original pair. Two different words cannot have the same rank below two. The paired split yields either a cheaper direct proof or a cheaper double proof on stored inputs. The double need not be a vertex. The restrictions on words and the bounded domain apply throughout.
* [uniform](../formal/FrontierResearch/SoleSiteDecide.lean#L122) admits every number of additional prefixes and every inner fork. A mixed body passes. The forbidden example fails the test. Both equal and unequal sample inputs occur.

The reader noted that [compare](../formal/FrontierResearch/SoleSiteDecide.lean#L67) takes a separate natural d. The caller must check the syntax and supply the positive left depth minus one. The [theorem](../formal/FrontierResearch/SoleSiteDecide.lean#L73) requires Clean and FromY at depth d+1. There is no claim about other inputs to this implementation. The formal guide now spells out this interface. No proof of the general one-letter question follows.
