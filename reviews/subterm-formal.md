# Reading the Lean subterm lemma

13 December 2026 · [issue 303](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/303) · A191 · independent source reading by Codex subterm_lean_reader, recorded by the integrator

The reader compared [the ordinary argument](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/96bcb0d8a70e0fb5812c13df14631b823950d6a8/notes/2026-12-13-sole-subterm.md) with [the Lean file](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/0883908fad312021dd4cd5fb0a0b9ed9a529dc0d/formal/FrontierResearch/SoleSubterm.lean). Verdict PASS for the obstruction. This reading did not compile Lean. [Separate replay evidence](../results/subterm-check.json) covers the build.

* [code](../formal/FrontierResearch/SoleSubterm.lean#L15) expands the call literally. [Part](../formal/FrontierResearch/SoleSubterm.lean#L29) has an inner step to the argument only. Height uses the expanded body. Strictness follows from the height inequality in the conclusion's hypotheses.
* [Good](../formal/FrontierResearch/SoleSubterm.lean#L24) and the outer FromY check impose the required depths. The formal result covers the paper's grammar and permits further outer arguments. In particular, the Lean condition on B alone allows y y. Its second child is not a G from the article. This additional generality is confined to separation.
* [Alignment](../formal/FrontierResearch/SoleSubterm.lean#L122) uses saturated states. The alphabet condition propagates, [cancellation](../formal/FrontierResearch/SoleProof.lean#L106) preserves the strict bound and [the induction](../formal/FrontierResearch/SoleSubterm.lean#L175) extracts a strictly smaller proof index each time. [Completeness of the four rules](../formal/FrontierResearch/Traces.lean#L171) supplies the link to full conversion.
* The closed [rank collision](../formal/FrontierResearch/SoleSubterm.lean#L265) uses only the fixed atom. [Failure of the depth check](../formal/FrontierResearch/SoleSubterm.lean#L282) accompanies a [genuine one-step conversion](../formal/FrontierResearch/SoleSubterm.lean#L297). The generic theorem allows variables as well.

The reader found no logical mismatch. The Lean file contains neither test 2 nor the full finite algorithm from the paper.
