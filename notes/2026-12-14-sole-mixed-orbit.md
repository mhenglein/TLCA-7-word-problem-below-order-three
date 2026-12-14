# When a mixed product changes its own argument

14 December 2026 · [A263](../research/approaches/A263.md) · ordinary argument

**Theorem.** Given a list v₁,…,v_m of x and y, including an empty list, fix

    P x y = x A(x,y),        A(x,y) = y x x v₁ … v_m ((y x) y).

Full untyped βη conversion of the translations of two arbitrary finite nonempty application trees of this P is decidable uniformly in the list.

The final argument violates the third exclusion in the [product lemma](2026-12-14-sole-raw-values.md). There is a real obstruction. With x a rigid value r and y a stack of positive index j, computing the final argument requests the same kind of product with a larger parameter. We keep this product as a unary symbol. Every two choices of the right child give the next request. Looking left distinguishes these requests from periodic behavior and tells us exactly how to match them. The other equations can then be handled by a finite graph.

## 1. Values and names

Use [C121](../research/claims/C121.md) to replace full conversion by conversion in all application contexts using (P a) b → a A(a,b). Write ≡ for conversion. A single prefix P cancels by the common weak reduct criterion. Put S₀=P and Sᵢ₊₁=P Sᵢ. A stack nᵢ denotes Sᵢ. A nonstack is σᵏr, for k≥0 and a rigid term r. On stacks σ increments the index. On nonstacks it is a unary constructor. Use the following rigid terms.

| Term | Range | Word represented |
| --- | --- | --- |
| J(r,b) | b any value | the application of the representatives |
| K(i,j) | i>0, j≥0 | hᵢ(Sⱼ) |
| Zₖ(r) | k≥0 | (Pᵏ⁺¹ R) P |
| Yⱼ(r) | j>0 | (P R) Sⱼ |

Here R represents r, a power of P means that many prefixes and

    h₀(u)=u,          hᵢ₊₁(u)=hᵢ(A(Sᵢ,u)).

Thus Sᵢ u ≡ P hᵢ(u) by induction. All terms are finite. The two unary symbols distinguish a zero right stack from a positive one. Use B₀(r)=Z₀(r) and Bⱼ(r)=Yⱼ(r) for j>0.

Calculate a product with the following rules. In a body calculation use this same product for each application.

    n₀ · b = σb,                 r · b = J(r,b),
    nᵢ · nⱼ = σK(i,j)            (i>0),
    (σᵏ⁺¹r) · n₀ = Zₖ(r),       (σr) · nⱼ = Yⱼ(r)         (j>0),
    (σa) · b = a · A(a,b)        in every remaining case.

**Totality.** Two nonstacks give a rigid result, using no new K, Z or Y. Induct on their combined prefix count. In (σa) · b the body is A(a,b), with x replaced by the predecessor a. Every bottom pair has one leaf of each variable. The substituted values can coincide. Each application already computed is rigid. Every sum in this body is thus at most the original sum minus one. The final application also has smaller sum. For example, put F=K(1,0). The closed word (P P) P gives σF. The square (σF) · (σF) calls F · A(F,σF), whose first body application (σF) · F uses A(F,F). The successive prefix sums are two, one and zero.

Next induct on j for the two mixed orders. Compute nⱼ · a for every nonstack a first. At j=0 this is σa. Otherwise A(n_{j−1},a) starts with a · n_{j−1}, rigid by the previous stage. All further applications on the spine and the one in the last argument have rigid operators after this initial product. Thus nⱼ · a is a single prefix on a rigid term by the previous stage, including the prefix rule when j=1.

Now a nonstack on the left of nⱼ gives a rigid value. A rigid left operand and the two exceptional cases are immediate. Otherwise j>0 and the left operand is σa with a nonstack. Compute nⱼ · a=σu with u rigid. The next application to a uses two nonstacks. The final argument (σu) · nⱼ is exactly Yⱼ(u), allowed without recursion. The intervening spine is rigid. The final product with a uses two nonstacks. This finishes the induction.

When a right operand r is rigid the preceding left stack calculation is particularly simple. Put H₀(r)=r. To form Hⱼ(r), start with r and for t=j−1,…,0 replace the current rigid v by

    A(n_t,v) = v n_t n_t v₁' … v_m' ((v n_t) v),

using J for every application and substituting n_t,v in the list. Then nⱼ · r = σHⱼ(r). This context creates no K, Z or Y.

## 2. Equations and exactness

Use one rule for each exceptional product, oriented towards its calculation by the last clause. For each K remove the common prefix.

    K(i,j) → H_{i−1}(A(n_{i−1},nⱼ)),
    Zₖ(r) → a · A(a,n₀)         with a=σᵏr,
    Yⱼ(r) → J(r,A(r,nⱼ)).

In the first line the input to H is rigid. At j>0 the spine starts with σK(j,i−1) and the second application gives B_{i−1}(K(j,i−1)). At j=0 the first two applications give nᵢ and σK(i,i−1). The third application, including the last argument when m=0, makes the result rigid. Each rule has a J root. In the last two lines r stands for any rigid term. The right sides are finite contexts computed once with a rigid variable. This works because no operation looks inside a rigid operand. Substitution for that variable commutes with the product by induction on its finite computation.

Let ≈ denote the finite congruence of these rules under the constructors of the indicated sorts. Every rule preserves the outer category and prefix count. Two related stacks are identical. Related prefixed values have related predecessors. Consequently the product respects ≈. Induct on its computation, using congruence directly for a rigid left operand and for K, Z and Y, and applying induction to each subproduct in evaluation order in the last clause. Now (σa) · b ≈ a · A(a,b) even at every exception, by the three rules. Thus evaluation at n₀ and the product sends convertible words to related values.

Conversely the representative of a product converts to the application of the representatives. This follows by induction on the same calculation using Sᵢ u ≡ P hᵢ(u) and the literal representatives of Z and Y. Each Z or Y equation is valid on representatives by a root step, followed by this product property. For K, prefixing both representatives gives words convertible to Sᵢ Sⱼ. Cancel P. Every word converts to its value's representative. Therefore

    s ≡ t    if and only if    value(s) ≈ value(t).

**Common reducts.** The three expansions above are confluent. For detail, allow a parallel step that independently acts in arguments and may also expand the old root, substituting the resulting arguments. Two such steps from the same term join by parallel steps. Induct on the term. Join the arguments first. If both expanded the root, use the joined arguments in each copy in the same right side. If only one expanded it, expand the other to this same term. The remaining case just joins arguments. This argument includes the ground K rules. Parallel steps include single steps and are finite sequences of them. The diamond property therefore gives confluence. Hence ≈ means having a common finite forward reduct. In particular equality projects through J and σ.

## 3. Three kinds of right path

At a rigid root, open its rule if necessary to expose J. Write L and R for its left and right children. Equality respects these projections. In particular R(Yⱼ(r)) refers to the right child after opening the request. R may stop being rigid. The following formulas specify what happens. Set d=m+3.

**Ground constants.** For j>0 put u=K(j,i−1). The body in the rule for K(i,j) is built by starting at B_{i−1}(u), appending the m stack arguments, then Bⱼ(u), using J. Thus all positive second indices can be eliminated by expanding these K rules only, since the sum i+j drops by one. This also eliminates such K inside the other right sides. Keep only Fᵢ=K(i,0) for i≥1. The letter F in this note uses the first index itself.

The body in the rule for Fᵢ first reaches σu where u=K(i,i−1). Its final argument is **σFᵢ**, since (n₀ · n_{i−1}) · n₀ = nᵢ · n₀. In particular Fᵢ can request itself even for i>1.

* If m=0 the body gives J(u,A(u,σFᵢ)).
* If m>0 use the first stack argument n_t to form B_t(u), append the other m−1 stacks by J, and append σFᵢ by J.

Apply H_{i−1} to this body. For i>1 eliminating the positive K in u ends at F₁. Indeed (i,i−1) goes to (i−1,i−1), and (a,a) goes to (a,a−1). At i=1 we have u=F₁. This describes a finite collection of F rules for each input. Each rigid layer A(n_t,v) gives v after two right choices. After these layers the right path either stops at σFᵢ immediately or first goes into A(u,σFᵢ). In the latter case take its final argument ((σFᵢ · u) · σFᵢ) and then the right child σFᵢ. Thus every F has finite rigid right path.

Eliminating the positive K rules preserves equality exactly. Expand them in all terms and rule sides. This transformation sends each eliminated equation to an identity and the others to the displayed remaining rules. Conversely these rules follow from the originals. The common reduct proof applies again.

**A zero stack request.** The rule for Zₖ(r) starts with a=σᵏr. In A(a,n₀) we have n₀ · a = σa and the second application gives a · A(a,a). Append the m arguments a or n₀ by J to this rigid value. Call the result D. The final argument is (σa) · n₀ = Zₖ(r). Thus start at

    v = J(D,Zₖ(r)).

To calculate a · v, for t=k−1,…,0 replace v by A(σᵗr,v), then return J(r,v). Each replacement gives a rigid value whose second right child is the old v, since its final argument is J(J(v,σᵗr),v). Hence after 2k+2 right choices we return to Zₖ(r). No other new named request was made. In particular the right path repeats up to equality.

**A positive request.** Put u=Hⱼ(r), j>0. From nⱼ · r=σu the second application gives J(u,A(u,r)). Append the m arguments r or nⱼ by J to this rigid value, obtaining Dⱼ(r). The rule is

    Yⱼ(r) → J(r,J(Dⱼ(r),Yⱼ(Hⱼ(r)))).

Its right path never stops. Only the last occurrence of Y is new. In particular H and Dⱼ introduce no Y, Z or F outside their argument. Every two right choices the parameter grows.

## 4. Recognizing the positive requests

On a rigid term record the right stack index or a star for a nonstack, then pass to L. Repeat forever. This always stays rigid. A path that instead takes R can stop at a stack or a prefixed nonstack. Equality implies identical observations by projection. No converse for infinite sequences is used.

Every such sequence eventually follows the left path of F₁. Indeed J, Y and Z pass to their left child or parameter, and the Fᵢ rules pass through the finite terms for u above. For i>1 these contain only F₁ after elimination of the positive K. At F₁ the observations repeat the block

    *                         if m=0,
    * 0^{m−1} *               if m>0.

For m>0 the first star is from the final argument σF₁ and the last is from Z₀(F₁). In all cases this part has no positive index.

The observations of Hⱼ(r) prepend blocks U₀ … U_{j−1} to those of r. The block U_t has length d. It starts with a star for the final argument, uses the reversed list with t for x and a star for y, then ends in t,t.

**No positive iterate of Hⱼ on r is equal to r, for j>0.** Equality would make the observation sequence a repetition of this nonempty string of blocks. For j>1 the string contains a positive index. For j=1 and m=0 the repeated zero contradicts the eventual stars. For j=1 and m>0 the infinite tail would have periods d and m+1=d−2, hence period two. Indeed a shift by two followed by d−2 gives the same entry as a shift by d. But a repeated U₀ contains two consecutive zeros and also a star. This is impossible. The same argument applies to a parameter already obtained by iteration. Thus no Yⱼ(r) has a periodic right path even up to equality. Any return after p>0 steps would give one after 2p steps, and projection to L would equate r to its pth iterate.

There are two positions on a positive right path. They can never be confused.

* A request Yⱼ(r) cannot equal R(Y_l(s)) with j,l>0. Otherwise apply R then L. This equates Dⱼ(r) to H_l(s). If the last list entry is y, the first observation of Dⱼ(r) is j and that of H_l(s) is a star. If it is x, the second observation of H_l(s) is zero. The second observation of Dⱼ(r) is j or a star, since the next right child in its left spine is a list entry or A(u,r). With the empty list the second observation of Dⱼ(r) is the first of Hⱼ(r), a star, and that of H_l(s) is zero.
* Two requests Yⱼ(r),Y_l(s) are equal exactly when j=l and r≈s. Necessity of parameter equality follows by L. Two right choices followed by L give Hⱼ(r)≈H_l(s). If j<l, cancel the first j observation blocks. The sequence for r must then equal that for s with Uⱼ … U_{l−1} prepended. Repetition would give positive indices forever. Interchange the sides for l<j. Sufficiency follows by congruence.

The following shortcut uses **one final T and only leaves before it**. In the [general comparison](2026-12-14-sole-relay.md) the right path need not return to Y, so compare actual observations and children there. Here, to compare Yⱼ(r) with any rigid t, follow literal right children of J in t until a different root is reached. Reject a nonrigid value, an F or a Z. Indeed a matching right path would never stop and could not become periodic. For the latter point, a repeated position even after some initial steps would give a repeated even position by doubling the period and moving one step if necessary. This contradicts the iterate argument at the new parameter.

If t ends in Y_l(s), the number of right choices must be even, say 2q, and j=l. Odd length would match a request against the other position. Compare Hⱼ iterated q times on r with s. Also compare every corresponding pair of left children along the 2q choices. These conditions are necessary by projection and sufficient by the displayed expansion and congruence. No further test of the positive right path is needed.

## 5. A terminating comparison

Measure a term by the maximum nesting of Y on a branch, assigning a fixed weight to each F leaf. Give F₁ weight zero. Its rule has no Y, including when m>0. For i>1 give Fᵢ the maximum Y nesting in its expanded rule with Fᵢ and F₁ counted as zero. This works because no occurrence of Fᵢ lies under a Y. In the case m=0 the two-nonstack product forming A(u,σFᵢ) introduces no names. In the other case σFᵢ is just the final argument. The H layers introduce no names either. Thus opening an F does not increase the measure. Nor does opening a Z, which uses only its own recurrence and the given parameter. Taking a child cannot increase it.

Induct on the sum of the two measures. A comparison with a Y root is answered by section 4, using only smaller sums. Every left child examined on the Y side is built from its parameter by applications of H and D without new names. The last comparison also drops the outer Y. On the opposite side only descendants or the last parameter are used. The case of sum zero needs no Y rule. For each Y test evaluate the generated H and D comparisons recursively by this induction, starting new finite tables for those comparisons as needed. These auxiliary terms need not already belong to the parent table.

For a fixed comparison, close its two terms under taking subterms and opening F and Z at the root, but never Y. This gives a finite set. The ground rules involve only the initial F indices and F₁. They supply a finite list of further Z subterms. Opening Zₖ(r) can give only that same Zₖ(r) or names already in r. In particular opening an inner occurrence in its enclosing context is not an operation of this closure.

On pairs from this finite set take the **least** table generated as follows.

1. Accept identical terms and the positive answers of the Y test. Pairs involving a Y root use only that test or identity.
2. Accept equal constructors when their children are accepted, including Zₖ at the same index with accepted parameters. Stacks agree only at the same index.
3. On either side accept a comparison if opening a root F or Z gives an accepted comparison with the other side unchanged.

All entries imply equality. For completeness, take a common finite reduct. Induct on the size of that common reduct. Y at the start is already handled by the exact test. When neither root opens, either equal constants agree or corresponding children have smaller common reducts. If a root opens, it may have taken steps in its parameter before opening. Open first instead. The changes of parameter can be repeated in every copy to reach the same reduct. For the induction, open **both** roots that open on their respective paths. Both resulting terms have the same outer constructor J, so the child comparisons have strictly smaller common reducts regardless of any duplicated steps. The other side, if it did not open, was already J. Use the constructor rule followed by the root rules. This proves completeness.

A literal cycle in the finite table without a base case gives no evidence for equality. This terminates the comparison and proves the theorem. ∎

The proof uses the position of the final argument twice, in the two-step return to a request and in the observations on the left. It gives no procedure when this argument occurs in arbitrary positions or when x x or y y is allowed in a tail. Only the [conversion step](../formal/FrontierResearch/SolePrefix.lean#L148) is formalized here. The [full one-letter question](../research/questions/Q005.md) remains open.
