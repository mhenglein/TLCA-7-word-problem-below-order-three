# Checking the ordinary bound on bare endings

13 December 2026 · [issue 268](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/268) · [A155](../research/approaches/A155.md)

**Review status.** The separate reading is tracked in [issue 268](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/268). The finite check below is the integrator’s own test.

The proposed proof uses the corrected hypothesis on **every** x-headed application. For the colliding example (y (x x))(y y), the only x-headed application is x x. There is no direct y x or subterm (y L) y with x in L. Thus the three conditions apply. This example separates the failure of update injectivity from the question of deciding comparisons for that letter.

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
