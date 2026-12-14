# Reviewing the delayed final layer

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](../notes/2026-12-14-sole-uniform-both-route.md) · local base `20a420d1e9fb2817193a406b8f84d2a99721a83a`

**Finite decision.** An independent read-only mathematical
review of the [longer-path lemma](../notes/2026-12-14-sole-uniform-spines.md)
at SHA-256 `29c238fd1396c09f2d3216e0ed22b4c0b1cfd129224d5ed1109090c4d0717945`
gave **PASS**. The bounded left derivatives of D handle
deviation inside a unary path. One enlargement by
residuals on base arguments suffices for closure.
Ground ends are smaller in scope than the annotation
representatives. At a residual, use the suffix of
the original frame, so stopping cannot change inside
that frame. Exposed children are still described by
fixed strings and a suffix or by fixed ground terms.

**Application.** Two independent readers split the
[decision argument](../notes/2026-12-14-sole-uniform-both.md)
at SHA-256 `cdaacbe3ce0aa0f30a0326c32efe5793e0a0aaa41e39017676159b0c5275a07f`.

1. **PASS** on §§1–2. The first reader checked both
   induction orders, the representative equations
   including the double prefix, projection and common
   reduct arguments, safety and the positive restriction.
   Clarified that σa in the nonstack clause has a
   nonstack a, and the dj left choices at a left
   stack count from H_j after stripping.
2. **PASS with correction** on §§3–6 under §§1–2.
   The second reader found that positive weight can
   increase at an extra small off-diagonal literal
   produced in the last zero layer. The inequality
   now applies to the inner successors, with fixed
   exceptions covered by the baseline N. At
   V₂=(x x) (x (x x)) the outer layer at K(2,1)
   gives K(1,2), increasing w from one to two.
   The reader checked the shifted indices, maxima,
   jumps, ordered sets, deletion and finite comparison,
   and confirmed the four unit increases in §6.

The [bounded control](../experiments/sole_uniform/README.md#both-kinds-of-square)
also found the extra small literal and a failure of
exact equality of the full high-label set with the
maximizers alone. Added both qualifications in §§2–4
and tested them. In §2 the affected steps are b,
the test on large minima and the last-opening bound.
In §5 the baseline absorbs all the extra small
records. Lower U on the original parameter obey the
same upper bound and are never ancestors of a
selected high target. These repairs do not change
the decision domain. Final proof SHA-256
`5e9607705908bf3ad20a665592348c7f72843769151d9d7e3fbbb98d333627a9`.

**Status.** Ordinary proofs with bounded computation,
using the earlier abstract [descent](sole-uniform-shortest.md)
and [C121](../research/claims/C121.md). The concrete
argument is outside the Lean inventory. The positive
tie in this larger family remains open here. The next
question is whether the locations of both exits
distinguish the two tied sources.
