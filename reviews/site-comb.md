# A second reading of comparison by argument lists

13 December 2026 · [A172](../research/approaches/A172.md) · [original version](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/561f8163847ccb1bc55032bd971b6da3895a93d7/notes/2026-12-13-sole-left-comb.md)

The independent reader checked that C019 concerns full βη conversion on open words, that no head step loses a free variable, and that a saturated application stays unready. Testing P z against an unready word on a fresh w leaves w as the last argument on the right. On the left a last z fails immediately, while a last w forces w in the operator. The reader verified P Q z → Q z Q → Q Q Q z for x y x together with y y y x. The partial and saturated words must be allowed to compare. The self-loop of y x x at P P P cannot prove a false equality by the least closure.

## Objection and resolution

The reader took a possible interpretation of an exact root to include a head step with trailing arguments. For P x y = y x y the step P P R S T → R P R S T can exceed the bound on stored lists. This would be a genuine defect in that interpretation. Rule 2 uses only the entire application (P a) b with exactly two arguments. An additional argument makes the contraction internal to the operator, which keeps its last argument fixed. The internal path can be restored after the split or test.

The reader proposed retaining at most one exact step. More than one is possible, even a self-loop. The [clarification](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/commit/925245980379c9fdf350ce17175c3f871faa813a) retains the initial sequence of such steps in the given finite proof, however long. Every retained result fits the square. Only the first split or test lowers cost. The revision also spells out the two variable cases, the meaning of partial and the link to C019. On rechecking this diff the reader reported no remaining substantive objection. The initial sequence is in a finite proof, with no a priori bound on all reduction paths.

The singleton cases use C005, C001 or linearity separately. No Lean verification of the new procedure was assumed or performed by the reader.
