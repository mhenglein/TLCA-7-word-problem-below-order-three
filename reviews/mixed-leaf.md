# Reading the comparison with partial right inputs

13 December 2026 · [issue 315](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/315) · A203 · independent read-only mathematical review by Codex mixed_leaf_review, recorded by the integrator

The reader reconstructed the ranks, state construction and three exclusions at [d0c3f46](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/d0c3f46272566fa89fba20774a2da1b40c7067ee/notes/2026-12-13-sole-mixed-leaf.md). No mathematical counterexample was found. The first verdict required two repairs and a separate clarification.

1. When both operators fire, B(t,v) and B(z,u) need not be identical. In the bare and rank-one branches the original requested pair v,u is identical. The [revised rule](../notes/2026-12-13-sole-mixed-leaf.md#putting-the-rules-together) uses a cheaper proof t≡z from the doubles and congruence with v=u. It does not ask for literal identity of the fired words. No cost bound on the reconstructed proof is needed for soundness.
2. The note now checks a square under a non-bare substitution. It is saturated. If its operator is partial, its site data have the required bounds, including the case of a call. The advance of a bare state from a call gives only the small fixed F(P). Thus only a non-call with a bare last input needs the special rule. The [previous domain](../notes/2026-12-13-sole-subterm.md#why-the-domain-suffices) remains sufficient elsewhere.
3. At a double D(h), the rank n+2 for a bare opposing argument u is the whole rank of B(z,P). The alternatives n+1 and n+2 for non-bare u are last ranks. The [updated split](../notes/2026-12-13-sole-mixed-leaf.md#splitting-the-generated-states) separates these quantities.

Independent recheck by Codex mix_leaf_final compared these three edits with d0c3f46. The reader confirmed that the original pair now uses congruence with no extra cost assumption, that all small and non-bare substitutions are covered, and that whole rank and last rank are distinguished. All three points were resolved. This is a review of the ordinary decision procedure.
