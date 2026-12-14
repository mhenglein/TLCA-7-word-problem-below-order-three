# A single exit allows an infinite system of stack equations

14 December 2026 · [A243](../research/approaches/A243.md) · ordinary proof

The letter

    P x y = x (y x x (y (x y)))

generates unboundedly many [stack equations](2026-12-14-sole-raw-values.md) starting from just K(1,1). Nevertheless full βη conversion of any two closed P-trees is decidable. The reason is that **every way out of a sufficiently large finite set goes through the same constant**. We prove the general fact first.

## A lemma on equations between finite trees

Use finite trees made of constructors and special constants called markers. Each marker c has one designated finite tree R(c) with a constructor at its root. The possibly infinite list of equations c=R(c) generates a congruence by finite proofs only. There are no variables in these equations. Write c→R(c) for a forward expansion, available at any node. A marker reaches another if the latter can occur in some finite expansion of the former, including zero steps.

Let S be a finite set of markers. Let e be a marker outside S. Assume

1. every R(c) with c in S contains only markers in S or e,
2. e reaches infinitely many different markers.

**Lemma.** On all finite trees using only markers in S or e, the original congruence agrees with the congruence of just the equations indexed by S. In the smaller system treat e as a free constant.

**Proof.** For a marker z define δ_z(u) as the least depth where z can appear after finitely many expansions of u. Use ∞ if no such occurrence exists, and count the root at depth zero. For a constructor this number is one plus the minimum of the children's numbers, with empty minimum ∞. At a marker c different from z it equals δ_z(R(c)), since to reach z the first step must expand c. Thus every step, in either direction, **except an application of the equation for z** preserves δ_z in all contexts.

It follows that e cannot be congruent to any different tree u over S and e. Otherwise choose a finite proof. Choose a z reached from e, outside S and distinct from e, whose equation the proof never uses. This is possible by hypothesis 2. Then δ_z(e) is finite. Any occurrence of z reached from u must arise through e, by hypothesis 1. Trace that occurrence back along the path of substitutions. At the first e on this path, its position has depth at least one. Indeed u is not e, and the right side of every marker equation starts with a constructor. Hence δ_z(u)≥1+δ_z(e), a contradiction. The choice of z is used only in the proof.

Forward expansion is confluent since different redexes are disjoint constants and each has a unique replacement. Thus a finite zigzag gives a common forward reduct. Take the two forward paths to it, starting at the congruent trees over S and e. Induct on their total length. If either input is e then both are e by the preceding argument. If one input is a marker from S and its path takes a step, take that step at the root and apply induction using hypothesis 1. The same holds for the other input. A marker whose path is empty can otherwise meet only the same marker. In the remaining case both roots are constructors. They agree, and the paths split into corresponding child paths. To cover an unchanged or single child carrying every step, use the **height of the common expansion as a secondary induction parameter**. For the children the total length does not increase and this height decreases strictly. Combine the child equalities by congruence. This proves the forward implication. Inclusion of equations proves the reverse. ∎

The assumption on e matters. For instance if e has only the equation e=c with c an ordinary nullary constructor, omitting that equation separates e and c.

## The decision theorem

Keep the shape and test 1 from [the finite-equation construction](2026-12-14-sole-raw-values.md). Thus d≥3,

    P x y = x (y x x V₃ … V_d),

and no V contains x x, y y or (y U) y. The first two x arguments are successive applications to y. The V may be arbitrary finite application trees subject to these conditions and the following replacement for test 2.

Evaluate each V in the two assignments (x,y)=(0,1) and (1,0). A star in either child gives a star. A pair 0,b of numbers gives b+1. A pair a,b with a>0 gives a star and records the ordered pair (a,b). Inspect all nodes. Define the weight w(a,b)=max(a−1,b).

Require that the recorded pairs of weight greater than one, across both runs and all V, consist of **one distinct pair (p,q) of weight two**, and that it occurs in the (0,1) run. Repeats are allowed. With no such pair the previous theorem already applies.

**Theorem.** For all lists passing these tests, full untyped βη conversion of arbitrary closed P-trees is decidable, uniformly in the list.

**Proof.** Use the reduction to ground equations K(i,j)=W(i,j) of the previous construction, which uses only test 1. In particular the reduction includes [C121](../research/claims/C121.md) to handle unrestricted conversion. Equations are indexed by i≥1 and j≥0. Every W has a constructor at the root. In detail the computation of A(n_{i−1},nⱼ) uses at least three arguments and obtains rigidity by applying a member of D to something. Such an application returns a J tree because a rigid left operand returns J and a prefix on one eventually removes that prefix. If a positive stack is then applied to this rigid input, it peels down to n₀ on another J tree. Thus removing the last prefix in the definition of W still leaves a J.

For b≥1 put

    e_b = K(p+b−1, q+b−1)   if q>0,
    e_b = K(p+b−1, 0)       if q=0.

Its weight is b+1. Pick M at least one, at least the maximum height of any V, and at least the weights of all markers appearing in the two input values. Let S consist of all markers with weight at most M. We verify the lemma for S and e_M.

**Only one exit.** For K(i,j) in S, the initial y x x produces a marker of weight at most M. Additional markers can only arise inside the V, since no mixed or two-D product creates a new marker. With both indices i−1,j positive or both zero the previous bound applies unchanged. If only one is positive, say b, replacing its test value 1 by b increases each positive intermediate number by b−1 and leaves zeros and stars unchanged. Indeed a numerical application must start with the bare zero variable. Its right child cannot be that variable by test 1, so the right answer is positive. Adding one to that answer gives the induction step. Every recorded pair formerly of weight at most one now has weight at most b. The exceptional pair becomes exactly the indices of e_b. This exceeds M only at b=M. Thus the sole possible external symbol is e_M.

**Unbounded reach.** In the (0,1) run some subtree yields a number at least two as an input to the exceptional pair. This requires a subtree x y. The only zero is a bare x. Test 1 excludes x x, so a numerical application cannot return one. Only the bare y returns one. The first application giving a result above one is therefore x y. Consequently

* K(a,j) with a≥2 and j positive reaches K(a−1,j) from that x y,
* K(1,b) reaches e_b from the exceptional pair for every b positive,
* K(a,j) reaches K(j,a−1) for j positive and K(a,a−1) for j=0 by the initial y x x.

Here reach is literal occurrence in a forward expansion. Every marker in either input and every marker created by a stack product during evaluation remains a subtree of the result. Induct on the product calculation. The prefix and J clauses retain their arguments with markers. The stack-pair clause has no marker in either input and retains the new one. In the recursive clause both variables occur in A, so induction through its subproducts and the last application preserves all markers. Removing the final prefix also keeps all markers.

From e_b we can therefore reach a marker with second index b+1. If the second index is already b+1 there is nothing to do. Otherwise the first index must be b+2 and the third observation gives the required marker in one step. Apply the first observation until the first index is one. The second now gives e_{b+1}. Thus e_M reaches infinitely many markers, even though there are only finitely many markers in S.

By the lemma we may treat e_M as a free constant. Use finite congruence closure on both input values and the equations for S, as in the previous proof. There are at most (M+1)² equations. This proves the decision theorem. ∎

## Examples and boundary

For V₃=y (x y), the two runs record (1,2) in the first run and only (1,0) in the second. At M=1 the exit is K(1,2). It reaches K(2,3) and then K(3,4), and so on. Only the four equations for K(1,0), K(1,1), K(2,0), K(2,1) are needed to compare values of weight at most one **if the height requirement on M is removed for this example**. Indeed at (0,0) the inner x y gives one and the outer application gives two, without recording any pair. Alternatively the uniform bound M≥2 suffices.

For V₃=(x (x y)) x the outstanding pair is (3,0). The high operator is applied to a bare argument. The same proof works. Taking both of these V in one list produces two distinct exits. The lemma no longer decides whether the two free constants can be distinguished from each other or from expressions using the other exit. This is a limitation of the method. The [one-letter problem](../research/questions/Q005.md) remains open.
