# Stop just before several equations branch

14 December 2026 · [A250](../research/approaches/A250.md) · ordinary argument

Take the same letter P x y=x (y x x V₃ … V_d), d≥3, as in the [stack construction](2026-12-14-sole-raw-values.md). Keep the exclusions x x, y y and (y U) y in every V. The list containing both y (x y) and (x (x y)) x appeared to need two exits. Both exceptions come from evaluating the very same equation. Omit **that** equation and use its left side as the [single exit](2026-12-14-sole-infinite-stack.md).

## Test

Use the two numerical runs from the stack construction. Write X and Y for the respective sets of pairs recorded at (0,1) and (1,0). Visit both children. A star propagates, 0 applied to b gives b+1, and a positive number a applied to a number b gives a star and records (a,b). Write w(a,b)=max(a−1,b). Compute four small integers.

    A = max({0} ∪ {w(p,q)−1 | (p,q) in X, q>0})
    C = max({−1} ∪ {p−2      | (p,0) in X})
    H = max({0} ∪ {w(p,q)−1 | (p,q) in Y, q>0})
    J = max(A, C+H)

Here J is a number, separate from the constructor in the stack construction. C may be negative.

**Theorem.** If no V contains x y, or if J≤1, full βη conversion of any two closed P-trees is decidable uniformly in the list.

The [earlier proof](2026-12-14-sole-raw-values.md) reduces this question in both directions to finite congruence proofs over the equations K(i,j)=W(i,j). Only the subtree exclusions were needed for that reduction. We give the finite set of equations to use. All constants are distinct symbols before taking congruence. A successor of K(i,j) is any marker occurring in W(i,j).

## Three kinds of transition

Separate the markers into K(i,j) with j>0, called positive here, and Fₖ=K(k+1,0) for k≥0. Write E_b=K(1,b) for b>0. Positive markers have level w(i,j) and Fₖ has level k. A marker of a positive level need not be a positive marker.

The following is the **whole** list of successors. The initial y x x contributes one. Each tail contributes exactly the pairs in its numerical evaluation. This follows from the product lemma and marker persistence. Products involving a nonstack value create no new marker. A marker created in a subcalculation cannot disappear, since the recursive product uses both inputs and the exceptional stack rule has marker-free operands.

* At K(i,j) with i≥2 and j>0, both numerical inputs are positive. Every application gives a star. The successors are K(j,i−1), and also K(i−1,j) if x y occurs in some V. Indeed only two leaves can give a pair, and they must be unlike. Levels cannot increase.
* At E_b the first successor is F_{b−1}. For every (p,q) in X with q>0 there is K(p+b−1,q+b−1), of level b+w(p,q)−1. A record (p,0) gives F_{b+p−2}. Thus positive successors have level ≤b+A and the largest F index is exactly b+C.
* At Fₖ with k>0 the first successor is K(k+1,k). Records from Y with q>0 give K(p+k−1,q+k−1). Hence the largest level of a positive successor is k+H. Any record in Y with q=0 must be (1,0). In fact the right child is a bare y and a numerical left application must have operator y, forbidden by (y U) y. The only possible F successor is therefore F_{k−1}. At F₀ all successors have level at most L, the maximum height of a V, with leaves of height zero.

The two shifts follow by induction. With just one zero variable and the other given a positive index b, stars and zeros stay as in the test and each positive answer increases by b−1. An application returning a number must have the zero variable on its left and a positive number on its right, since equal leaf children are forbidden.

## A cut that keeps one equation outside

Assume x y occurs in some V. Choose M at least L+4 and at least four greater than every marker level in either evaluated input. Suppose J≤1. Retain the following definitions.

* All positive markers of level ≤M, omitting E_M if J=1.
* All Fₖ with k≤M−J+C.

Both inputs lie inside. The bounds include the successors of F₀. Levels at ordinary positive markers do not increase. Retained E_b have b≤M−J, so their positive successors have level ≤M−J+A≤M. Their F indices fit the second bound. Conversely a retained Fₖ with k>0 gives positive levels at most M−J+C+H≤M. This proves closure if J=0. If J=1 only E_M can be outside.

For J=0, confluence suffices. A finite equality proof gives a common forward reduct, and both paths stay inside. For J=1 we verify unbounded reach from E_M. From any E_b with b≥M reach a positive marker of level b+1 as follows.

1. If A=1, use a maximizing positive record in X.
2. Otherwise C+H=1. Reach F_{b+C} and use its positive successor of largest level, including the initial successor when H=0.

Any positive K(i,j) of level r>0 reaches E_r. If j<r then i−1=r, so use K(j,i−1) first. When j=r the original marker already has the desired second index. In either case, if the first index exceeds one, use the x y occurrence to decrease it until it is one. Thus E_b reaches E_{b+1}. The single-exit lemma applies. It is legitimate to keep E_M as a free constant even though expanding it reaches arbitrarily high levels.

## Without x y

Suppose x y occurs in no V. In the X run the only possible pair is (1,0). Indeed any numerical application would have to start with an x y somewhere. So E_b gives only F_{b−1}. From K(i,j) with i≥2 and j>0 the sole transition is to K(j,i−1). The sum of the indices decreases by one. In two such steps the indices both decrease by one. The chain stops at some E_r with r≤|i−j|+1, since if i=1 then r=j, and if j=1 the first step gives E_{i−1}.

This also bounds the effects of the reverse assignment. A positive successor of Fₖ with k>0 has index difference at most L+1. This holds for K(k+1,k) and for K(p+k−1,q+k−1), since p and q are positive numerical answers at most L+1. So after this positive chain the next F index is at most L+1. Direct F transitions from positive k decrease k. Successors of F₀ already have bounded level.

Let M be chosen as above. No F index reached from either input exceeds M. For an initial positive marker of level at most M−4 this follows from nonincrease of level up to the first F. The previous paragraph proves the invariant for all later F visits. Between visits positive levels are at most M+H. Thus we may compute forward closure within positive levels ≤M+H and F indices ≤max(M,L+1)=M, even if H is large. Confluence again suffices.

In all cases finite congruence closure on the retained equations and the inputs decides the question. The application to βη uses [SolePrefix.criterion](../formal/FrontierResearch/SolePrefix.lean#L148). The single-exit step is the ordinary lemma, with a [Lean version for binary trees](../formal/FrontierResearch/SingleExit.lean#L192). The transitions, these bounds and their use in the algorithm are ordinary proofs.

## What changed and what is left

* For y (x y) together with (x (x y)) x the numbers (A,C,H,J) are (1,1,0,1). This solves the two-exit example.
* For (x y) x together with x (y x) they are (0,0,1,1). Here growth uses both assignments.
* For y (x (x y)) they are (2,−1,0,2). From E_b we reach E_{b+2}. The retained equation for E_{M−1} could already leave the region at M+1.
* For (x (x y)) x together with x (y x) they are (0,1,1,2). Bounding the jumps of the two assignments separately by one does not bound the combined jump by one.

The last two cases need another argument. Failure of this cut says nothing about undecidability. Even a decision for all lists under the subtree exclusions would leave other non-erasing letters in [Q005](../research/questions/Q005.md).
