# Give each stack product its own equation

14 December 2026 · [A240](../research/approaches/A240.md) · ordinary proof

The [two-copy argument](2026-12-14-sole-copy-tail.md) permits a list of variables as a tail. It is possible to use whole application trees. The key is to leave products of two stacks unevaluated. Each gets a symbol and one equation between finite trees with no variables. The equations can be cyclic. We use only finitely many for a comparison.

## Statement

Fix d≥3 and one letter

    P x y = x A(x,y),        A(x,y) = y x x V₃ … V_d.

The displayed sequence of applications associates to the left. Test each V separately.

1. No subtree has the form x x, y y or (y U) y for any U.
2. Perform two calculations on V, assigning (x,y) the numbers (0,1) and (1,0). At a fork combine its two answers as follows. If either is a star, return a star. For two numbers 0,b return b+1. For two numbers a,b with a>0, **record** max(a−1,b) and return a star. Visit both children even if one is a star. Require all recorded numbers to be at most one.

**Theorem.** For every list passing these tests, full βη conversion of the lambda translations of arbitrary closed P-trees is decidable uniformly in the list.

For example start with V=(x y) (y x). In the first calculation x y gives 2 while y x records zero and gives a star. In the second the roles reverse. Both pass. Combining two copies of V by application again passes, so nesting and duplication have no fixed bound. The family also includes every tail of single variables.

By [C121](../research/claims/C121.md), conversion here coincides with having a common weak reduct, using

    (P a) b → a A(a,b).

We first work without any bound. The first test suffices to build the following exact reduction to equality in a system of equations between trees. The second test will bound the part of that system needed on a given input.

## Finite expressions for products

Use the stacks nᵢ representing Sᵢ=PⁱP, with S₀=P and Sᵢ₊₁=P Sᵢ. The other values form D. Each is a rigid tree r with zero or more prefixes σ on it. The rigid constructors are

    K(i,j) for i≥1, j≥0,            J(r,b) for rigid r and any value b.

The operation σ on stacks increments the index. On D it adds one prefix. Denote the number of such prefixes on a member of D by k. A rigid value has k=0. All values are finite. In particular K(i,j) is a single symbol with two integer labels.

Calculate the following product from top to bottom. A(a,b) on values means use the same body, interpreting application by the product.

    n₀ · b = σb,                  r · b = J(r,b),
    nᵢ · nⱼ = σK(i,j)             for i>0,
    (σa) · b = a · A(a,b)         in every remaining case.           (1)

The remaining case is an instruction only when the first three do not apply. The last identity will hold modulo equations also on two stacks.

**Product lemma.** The computation is total. With at least one input in D the result is in D, and is rigid if the left input is in D. Only the positive-stack times stack rule creates a K. With at least one input in D, every K in the result occurs inside an input. With a positive stack nᵢ on the left and a member of D on the right the answer has exactly one prefix on a rigid value.

**Proof.** For two D inputs use induction on the sum of k. A rigid left input is immediate. For σa on the left and b on the right, every application inside A(a,b) has smaller input sum. To see this, work from the leaves. Each computed application is rigid by induction. Two leaf children have to be different variables, by test 1. Thus the required sum never exceeds k(a)+k(b). This covers the initial y x x as well. The final product a · A(a,b) also has smaller sum.

Prove both orders of mixed product by mutual induction on the stack index j. At each j first compute nⱼ · b for all b in D. At zero this is a prefix. At positive j the calculation uses A(n_{j−1},b). Each nonleaf subtree in this body contains both variables. Every application therefore returns a member of D by the preceding stages or by the two-D case. The only possible stack input to such an application is a leaf n_{j−1}. In particular b · n_{j−1} is rigid. All later applications on this left spine are rigid. The outer product n_{j−1} · A(n_{j−1},b) consequently gives one prefix, also when j=1.

Now compute a′ · nⱼ for all a′ in D by induction on k(a′). A rigid operator is immediate. At a′=σa, evaluate A(a,nⱼ). Again every nonleaf subtree gives a member of D. A subproduct with left input nⱼ is available from the first half of this stage. For right input nⱼ the left argument can be x, so it is a and the count decreases. Otherwise the left subtree is itself an application. Its operator cannot be y because (y U) y is excluded. It therefore has a left input in D and already gave a rigid result by the calculation on subtrees. Applying that rigid value to nⱼ is immediate. The remaining products use two D inputs. The value of A(a,nⱼ) is rigid since nⱼ · a is in D and its next argument is a. This also gives rigidity of the outer result. No product between two stacks occurred in the mixed or two-D calculations. This proves the lemma.

## One ground equation per stack pair

For i>0 calculate W(i,j) by removing the prefix from

    σW(i,j) = n_{i−1} · A(n_{i−1},nⱼ).                               (2)

Indeed the value of A is rigid. For j positive the first two applications after nⱼ give σK(j,i−1) and then a rigid result. At j=0 they give nᵢ and σK(i,i−1), so the third argument makes the result rigid. All further applications at this level are rigid. Thus (2) gives exactly one prefix by the lemma or by the rule for n₀. Use the equations

    K(i,j) = W(i,j).                                                (3)

Let ≈ be their congruence under the constructors. These are ground equations. Only the indicated symbol, with those exact indices, is replaced, even if it occurs in its own expansion.

**Compatibility.** Replacing a K by the corresponding W, or conversely, preserves the outer category of a value and its prefix count. Any two related values therefore use the same cases of (1). The product respects ≈ in both inputs. For detail, induct on the finite calculation of a product, including all the subproducts performed to evaluate A. Related prefixed inputs have related predecessors because each equation is between rigid trees. Related stacks are identical. In the rigid case J preserves the relation directly, regardless of a change inside the left input or at its root. For the recursive clause use the induction hypotheses for the subproducts in their evaluation order, then for the final product. This proves compatibility without requiring that J be injective modulo (3).

Evaluate a word at n₀ and ·. By (1) and (2)–(3), (σa) · b ≈ a · A(a,b) on all values, including two stacks. Compatibility gives invariance under weak steps anywhere. Thus βη-convertible words have related values.

For the converse, give each marker a finite word without using any other marker. On words define

    H₀(u)=u,            Hᵢ₊₁(u)=Hᵢ(A(Sᵢ,u)).

By induction Sᵢ u ≡ P Hᵢ(u). Represent K(i,j) by Hᵢ(Sⱼ). Interpret prefixes by P and J by application. Write |a| for the representative. Then

    |a · b| ≡ |a| |b|

by induction on the calculation. The two-stack rule uses the preceding formula for H, the last clause uses one contraction and the other rules are literal. Both P |K(i,j)| and P |W(i,j)| therefore convert to Sᵢ Sⱼ, the latter by one step and (2). A common weak reduct of P u and P v gives one of u and v, since a single prefix has no root step. By C121 this cancels P in the displayed conversion. Thus each equation preserves conversion of representatives. Induction gives that every input word converts to its value's representative. This proves the exact equivalence

    s ≡ t    iff    value(s) ≈ value(t).                            (4)

## Why finite equations suffice

Assign K(i,j) weight max(i−1,j). Let L be the maximum tree height of a V with leaves at height zero.

**Bound.** Every marker in W(i,j) has weight at most max(L,i−1,j).

In (2) the computations outside A are mixed. Inside A, the initial y x x creates just the marker K(j,i−1) if j>0, or K(i,i−1) otherwise. These weights suffice. After y x x the result is in D, already rigid when j>0. When j=0 it is prefixed, so applying it to the first tail gives a rigid result. All further products on this spine create no marker. Each V is evaluated separately before it is attached. Only a positive stack applied to a stack can create another marker. The abstract calculation of test 2 is exactly the calculation of stack indices with every member of D replaced by a star, and every marker creation recorded by weight.

* If i−1 and j are both positive, any application gives a star. Recorded pairs consist of leaf indices, so their weights suffice.
* If both are zero, a subtree producing a number has index at most its height. Thus every recorded weight is at most L.
* Suppose one is zero and the other is b≥1. The same subtree gives a star, zero or a positive number as when b=1. Every positive answer increases from that calculation by exactly b−1. This follows by induction since a numerical result at an application can only be a prefix. Each recorded weight thus increases by at most b−1. Test 2 gives the required bound b.

Take M to be the maximum of L and the marker weights in the two computed input values. There are at most (M+1)² marker indices of weight ≤M. Keep only their equations.

**Conservativity.** Orient every equation from K to W, including those outside the bound. One step is strongly confluent. Two different occurrences selected for replacement are disjoint since the left sides are constants. Two replacements at the same occurrence agree by definition. Hence one-step reduction has the diamond property up to equality, and finite paths join by a rectangular grid of these diamonds. In particular congruent terms have a common forward reduct, by induction on a finite zigzag. At each step from a term within the bound the selected K is within the bound and so are all markers in its replacement. Induction along both paths to that reduct therefore uses only retained equations. The converse is immediate. This justifies forgetting all higher equations even though an unrestricted backward step could introduce a higher marker.

Finally take all subterms of both values and of the retained equations. Use distinct sorts for rigid trees, D and all values, with explicit inclusions of rigid trees into D and of D into values. The nᵢ are constants of the value sort. The prefix constructor on D has type D → D. Index increment on stacks was a calculation, not a constructor in the equations. Start by identifying the sides of each equation. Close equivalence under matching constructors with already equivalent children whenever both parent nodes occur in this finite set. This terminates. For completeness use the resulting classes as elements, adding a default element in each sort for missing applications of constructors. Interpret a constructor on a tuple of classes by the class of a listed node with those children if available, and the default otherwise. The closure makes this well-defined. Every listed term evaluates to its own class, so two distinct classes are separated in a model of the equations. Conversely every identification was valid in the congruence. This finite calculation decides (4).

## Boundary checks

The constant K(1,0) can reappear inside its own equation. No normalization of (3) is assumed. With tail (x y) y, the calculation of W(1,j) for positive j uses K(j+1,j), of the very same weight j. Keeping an entire finite set at each weight avoids any assumption of strict descent.

Dropping test 2 can break even finiteness of the equations reached from one input. Take V₃=y (x y). From K(1,j), j≥1, this tail creates K(j,j+1). From K(a,j+1) with a≥2 its inner x y creates K(a−1,j+1). These markers persist since (1) discards neither argument. For clarity, induction on the calculation proves persistence for every marker already in an input, including the recursive clause since both arguments occur in A. Thus K(1,j+1) is reached, and repetition gives arbitrarily large indices. This shows failure of the bound and of closure by simple forward enumeration. It does not settle the equality question for that letter.

The result concerns only the displayed bodies with two initial copies and the two finite tests. It leaves [the single-letter question](../research/questions/Q005.md) open.
