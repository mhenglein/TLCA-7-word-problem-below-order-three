# Checking the ordinary bound on bare endings

13 December 2026 · [issue 268](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/268) · [A155](../research/approaches/A155.md)

**Verdict.** The independent Codex reader found no objection to the ordinary decision under the three stated tests. The reader used the [note](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/e9e8514e482847932030ffbdeea0fab6efbb618d/notes/2026-12-13-sole-guard.md) and the earlier paper before the integrator's test below. This is outside Lean.

The proposed proof uses the corrected hypothesis on **every** x-headed application. For the colliding example (y (x x))(y y), the only x-headed application is x x. There is no direct y x or subterm (y L) y with x in L. Thus the three conditions apply. This example separates the failure of update injectivity from the question of deciding comparisons for that letter.

## What the reader checked

The reader tested the two substitution cases with a bare argument, both non-bare inputs, doubling and repeated calls. In B(a,u)=(u (a a))(u u), substituting u=P gives height at most 2M by the original t(a) bound. Substituting a=P is the case needed for call iterations. A new bare ending in the general proof can also arise from a subtree (y L) y. The third test ensures that L uses only y.

The reader wondered whether test 2, excluding y x, was stronger than necessary. The integrator found that deleting this test breaks the stated closure property. Let B=y x, M=2 and u=S⁴(P). Then R u satisfies the bounds with K=4. Its partial subtrees have height at most four, the entire word has height five and rank two, and no t(b) occurs. But B(P,u)=u P=t(S³(P)) violates the bound of two on the stored input at a bare ending. This challenges closure of the proposed set, without requiring that this state be reached from a given small input. B=y x itself is decidable by C089. The reader's suggestion could still work with a different invariant.

## Integrator's finite challenge

A direct check made with Python 3.12.5 enumerated 80 bodies and 23 single-letter shapes. In the following pseudocode the bound on size is the number of application nodes, trees are ordered and no two identical syntax trees are counted separately. The height of a leaf is zero. The predicate fits tests all three inequalities from [the proof](../notes/2026-12-13-sole-guard.md) on **every** subtree.

```text
for B in all trees over x,y with 1 to 4 application nodes:
    skip unless B starts at y and satisfies the three tests
    M = height(B)
    for a,u independently in all P-trees with 0 to 4 application nodes:
        skip unless fits(P a u, M)
        w = simultaneous substitution B(a,u)
        require fits(w, M)
        count whether some subtree P b of w has height greater than M
```

All 40,383 admitted substitutions passed. The final count with a partial above the smaller height was 6,324. These are finite checks only. They prove no closure theorem and are separate from the registered experiments and Lean replay.
