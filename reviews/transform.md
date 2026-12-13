# Reading the square argument comparison

13 December 2026 · [draft c457f17](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/c457f17126e6355ad05cc2aa358399cb9b827af7/notes/2026-12-13-transform.md) · [revision](../notes/2026-12-13-transform.md) · [issue 54](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/54)

## First reader on the single call and recovery

In [issue 55](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/55) an independent AI reader worked out the special case B = B(1,1), D = λa.B, A = D D, P = Q₀. Here are the transitions after identifying the reader's three pairs of renamed binders. Use the names of Section 3 of the proof.

| Core | All possible successors |
| --- | --- |
| P D | A(A,A) |
| A(A,A) | A(B,A), A(A,B) |
| A(B,A) | A(B,B), L(A) |
| A(A,B) | A(B,B) |
| A(B,B) | L(B) |
| L(A) | A(A,A), L(B) |
| L(B) | A(B,A), J |
| J | P D, L(A) |

Here A(t,u) denotes (t u) D, distinct from the argument A = D D. I checked all eight states and thirteen edges by closing P D under [direct contractions](../experiments/closed_binders/check_binders.py) with bound indices. All edges are β. The edge J to P D contracts below a binder. This count starts with the literal λa.B for D. The [eight-step example](../research/PLAN.md) instead keeps K B as a redex.

The reader agreed that the call can be marked by one inert symbol. They observed that P D₂ instead reaches B D₂, which exposes an abstraction. The marker must be specific to the call.

For the full lists in [issue 60](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/60), this reader found no missing contraction. They accepted the distinction between Y and Xⱼ at n = j and the recovery by outermost matching, conditioned on closed marks and the restriction on ordinary abstractions. In particular E(U) can hide another complete call. A step in U need not make progress. The revision spells out why U stays closed and why its erasure needs no termination assumption. The [ground comparison](ground.md) was reviewed separately by the same reader.

## Second reader on products and the larger question

In [issue 59](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/59) the second independent AI reader accepted the conditional reduction in Sections 1 and 5. They asked for an explicit classification of the call symbols as N, an induction for the inert product with an arbitrary number of wrappers, and a distinction between the auxiliary raw test and transfer to concrete terms. Sections 1, 4 and 5 now give these details. They checked the zero square case, the three comparisons of j with n in Q₀ Dⱼ, and Qᵢ D₀ for i > 0. In the case j > n it is the intermediate V V which gives D_(j−n−1). The remaining 2m−1 arguments still have to be processed.

In [issue 56](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/56) this reader proposed a general obstruction using P x y = (x x) (x (y y) y). I corrected two points in [A020](../research/approaches/A020.md). The update P (y y) y requires reduction to obtain a normal tree. The infinite list of different arguments alone does not prove that a finite description is impossible. Instead a surviving literal P P excludes one specific extension of the two value forms. There is no negative result for other representations.

## Integration

I rechecked both counts of extra arguments by stripping the tower binders. In the Y list the partially contracted application adds m−1 copies. Substituting in the pure letter adds 2m−2. For Xⱼ the application first discards the transformed argument, leaving j+1 copies needed by E and m−j−1 extra copies. These counts give the separate ground equations. At n = 0 they agree with [the repetition calculation](repeat.md). The raw table only supplies a rank bound through an original abstraction, which is why Section 1 uses a β witness.

These readings concern ordinary arguments. They do not cover the full TLCA problem, validate all program paths or constitute Lean verification. The integrator checked the revisions. There was no additional independent review of the revised text.
