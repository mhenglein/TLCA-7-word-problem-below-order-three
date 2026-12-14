# Comparing several growing requests

14 December 2026 · [A266](../research/approaches/A266.md) · ordinary proof

**Theorem.** Write T for the subtree (y x) y. Fix d≥3, let V₃,…,V_d be any list from {x,y,T} and set

    P x y = x A(x,y),       A(x,y)=y x x V₃ … V_d.

There is a uniform decision for full untyped βη conversion on all pairs of closed P-words. T abbreviates part of the body. There is only one letter.

If T is absent use [C120](../research/claims/C120.md). Otherwise the [single occurrence proof](2026-12-14-sole-position.md) has a problem when T occurs several times. A sibling on the chosen path can be another equally large request. Instead follow an arbitrary branch of **necessary** comparisons. Each side has a nonincreasing integer measure. When it stays constant on both sides, two growing requests must either meet at the same time or disagree at a specific finite observation.

## 1. The rules with several occurrences

Use the notation and product of [the mixed product proof](2026-12-14-sole-mixed-orbit.md). In particular S₀=P and Sᵢ₊₁=P Sᵢ are represented by stacks nᵢ. Other values are rigid r with zero or more prefixes σ. Use J for application of a rigid operator. All products with both inputs nonstacks are rigid. We explain every change needed in that proof.

In evaluating A with two nonstacks, each new T uses the already computed first product y · x once more, then applies it to y. This first product is rigid, so the prefix induction still works. For x=n_t and y a nonstack, y · n_t is rigid and T is again immediate. For x=a a nonstack and y=nⱼ with j>0, nⱼ · a=σu with u rigid. Every T now gives the same Yⱼ(u). With y=n₀ and x=σᵏr, every T gives Zₖ(r). This proves the same totality by induction on j. Each product in the two-copy spine after its first rigid result uses J. No calculation inspects a rigid argument.

Retain the rules of section 2 of the mixed product proof with this A. The representative, compatibility and parallel reduction arguments there use only these product properties, so they give exactly the same equivalence of full conversion and a common finite reduct in the value rules. Here are the relevant right sides in detail.

* With a rigid input v put H₀(v)=v. To form Hⱼ(v), successively use A(n_t,−) for t=j−1,…,0. At current rigid u each T in this layer is J(J(u,n_t),u). The layer uses only J, stacks and copies of u.
* At K(i,j), j>0, put u=K(j,i−1). As before the first two applications give B_{i−1}(u). Append each remaining argument by J. A T contributes Bⱼ(u) and a leaf contributes its stack. Apply H_{i−1}. Here B₀=Z₀ and Bⱼ=Yⱼ for j>0. Eliminate all K with j>0 by this expansion, which lowers the index sum in the K references.
* At Fᵢ=K(i,0) put u=K(i,i−1). We get σu after the first two applications. Each T supplies σFᵢ. Thus at the third application a T yields J(u,A(u,σFᵢ)), while a stack n_t yields B_t(u). Append all subsequent arguments by J, then apply H_{i−1}. In the eliminated form u uses only F₁. Indeed from (i,i−1) with i>1 two positive steps lead to (i−1,i−2). For i=1, u=F₁ and the first stack if used gives Z₀(F₁).
* At Zₖ(r) put a=σᵏr. Form A(a,n₀), which starts with a · A(a,a) after the first two applications. Append a, n₀ or Zₖ(r) by J at each tail position. Then apply the k layers A(σᵗr,−), t=k−1,…,0. At current rigid v each T in such a layer gives J(J(v,σᵗr),v). The result becomes the right child of J with left child r. No new names besides copies of Zₖ(r) occur outside r.
* At Yⱼ(r) with j>0 put u=Hⱼ(r). Its rule gives

      J(r, J(u,A(u,r)) b₃ … b_d),
      b_t = r, nⱼ or Yⱼ(u) according as V_t = x, y or T.

  All applications shown are J. The one-step computations A(u,r) and Hⱼ(r) use no names outside their inputs. In particular the **only** new occurrences of Y have addresses

      R L^{d−t} R        for V_t=T.

  Here L and R select the left and right child of a J after opening a named root. Each such occurrence has the same parameter u.

Use the earlier measure μ, the maximum nesting of Y on a branch. F₁ has weight zero. Give Fᵢ for i>1 the maximum nesting of Y in its rule with both Fᵢ and F₁ counted as zero. This is sufficient because an occurrence of Fᵢ itself in that rule never lies under Y. In the case A(u,σFᵢ), the two nonstacks are combined without new names. For other tail positions the same occurrence is merely prefixed. The H layers introduce no names. Thus none of the openings or child choices increases μ. At a Y root a path retaining μ must follow a displayed address to the next Y, since outside these copies the maximum is at most μ(r).

Closure under taking subterms and opening only F and Z **at the root** is finite for each starting term. Just the initial F indices and F₁ are needed. Each F provides a finite set of Z subterms. Opening a Z supplies only the same request or subterms already within its parameter as sources of names. There is no closure under rebuilding enclosing contexts.

## 2. Three observations

Record the right child at successive steps down a left spine, using its index for a stack and a star otherwise. Equality preserves all observations by confluence and projection at J. Every sequence eventually follows F₁. For J, Y and Z pass to their left child or parameter. For i>1 the left spine in the rule for Fᵢ leads through u to F₁. At F₁ the repeating block has length d−2. For V_d down to V₄ each leaf gives 0 and T gives a star. The last entry is a star from the J at the third application if V₃=T, or from Z₀(F₁) if V₃ is a leaf.

Hⱼ(r) prepends U₀ … U_{j−1} to the observations of r. Each U_t is the reversed tail with t for x and stars for y and T, followed by t,t. It has length d. We obtain three tests.

1. **Growth.** For j>0 no positive iterate of Hⱼ on r is equal to r. Otherwise the observations would repeat the prepended string forever. For j>1 this would give positive indices forever. For j=1 the tail would have periods d and d−2, hence also two. But U₀ contains two consecutive zeros and at least one star. These tests apply also to a parameter already obtained by iteration.
2. **Two requests.** Yⱼ(r) and Y_l(s) are equal exactly when j=l and r≈s. Project to L for the parameters. Follow any one of the displayed addresses and then L to obtain Hⱼ(r)≈H_l(s). If j<l, cancelling the common observation blocks gives the observations of r equal to Uⱼ … U_{l−1} followed by the observations of s. Repetition contradicts eventual absence of positive indices. The reverse order is symmetric. Congruence gives sufficiency.
3. **One step out of phase.** Suppose V_d=T. A term Yⱼ(r) cannot be equal to the right child of the expansion of any Y_l(s). From both take R then L and inspect observation number d−1, counting from one. On the first side we get the spine J(u,A(u,r)) b₃ … b_{d−1}. Its first d−2 observations come before u, and the next is the initial star of Hⱼ(r) since V_d=T. On the other side R gives Y_l(H_l(s)), so L gives H_l(s), whose observation d−1 is zero. This is a finite inequality test, including d=3.

## 3. The decision

Work down the two trees together, keeping the ordered pairs of terms on the current branch. Use the following rules. An unsuccessful necessary comparison rejects the starting pair.

1. Accept identical terms. Reject a repeated ordered pair on the branch. Also reject if, on either side, the same opposing term has already been compared on this branch with a Y root on this side, the current root on this side is Y, and the measure on this side is unchanged between the two visits.
2. Stacks must be identical. Prefixes on nonstacks must match. Remove matching prefixes. A rigid term can match only a rigid term.
3. For two Y roots use test 2, continuing with the parameters if the indices agree. For two Z roots with the same subscript compare the parameters. When the last tail is T and a Y root occurs, reject if the finite observation in test 3 differs across the two inputs. To run it, expose J as necessary. A missing rigid child on one side alone is a mismatch.
4. Otherwise expose J on each side by opening the root if needed. Recurse on both pairs of children.

The finite observation test stops a misaligned all-right path. There is no need to decide whether one input has the form of an expanded right child modulo congruence.

Here are the justifications for the rejection rules. Opening a named root to J preserves equality, and projecting gives necessary comparisons. For equal Z subscripts the parameter test is necessary by L and sufficient by congruence. For equal terms a finite common reduct of course exists. Along a branch of equal pairs the minimum size of a common reduct strictly decreases. Indeed a pair requiring J projection has a common reduct rooted at J even if one or both sides first changed a parameter. Open the root first and repeat those parameter steps in each copy. Thus the corresponding children have common reducts strictly smaller than the chosen one. A common reduct of two requests with the same name either still has the name at the root, in which case the parameter reduct is its child, or has J at the root, with the parameter reduct on the left. Prefix projection is immediate. Consequently literal repetition before success rules out equality.

For the second repetition test, the measure cannot have dropped and recovered. From a Y root to the next Y on that side, constant measure forces one of the displayed addresses. Projection to a parameter when both roots are Y would drop the measure. Hence the later request on this side has the same index j and a positive iterate of Hⱼ applied to the earlier parameter. It cannot be equal to the earlier request by observations 1 and 2. Equality of both to the same opposing term would contradict this. All acceptance rules preserve equality backwards, by congruence and the equations themselves.

**Termination.** Suppose an infinite branch exists. Discard a finite prefix so both measures are constant.

* If neither side sees Y again, finite closure forces a repeated pair.
* If just one side sees Y infinitely often, the other eventually stays in a finite closure. The second repetition test applies.
* Once both sides repeatedly see Y, each follows a concatenation of words R Lⁿ R determined by an occurrence of T. The two sequences of directions are identical, since step 4 chooses corresponding children. Along these words all intermediate roots are J. A simultaneous start would compare parameters or reject. It remains to exclude perpetual misalignment.

Take the next request on one side. The other is strictly inside a word. The common next choice must be R. This starts a word on the first side and finishes the other word, since there is no other interior use of R. The second side is now at a request, so the next common choice must again be R. This requires the word R R on the first side, hence V_d=T. But the new request already faces the right child of an opened request. Observation 3 rejects before this second choice.

Every branch is therefore finite. The comparison branches at most twice at a time, so the entire calculation is finite. Together with section 1 this proves the theorem. ∎

For example take the list T,x,T. The two paths are R L L R and R R. A comparison can change its choice at every request. Any later L aligns both paths, while an endless difference of one step along R R is detected at observation four after R then L. Keeping just one of the two recursive subtrees without checking the other would not suffice.

The proof is ordinary mathematics. [C121](../research/claims/C121.md) supplies the Lean conversion step. The weight, observation, branch and termination arguments here have no Lean certification. This treats copies of one specified subtree at separate positions, without arbitrary nesting in T. It leaves the [one-letter problem](../research/questions/Q005.md) open.
