# Counting left choices to a parameter that can itself expand

14 December 2026 · [A297](../research/approaches/A297.md) · ordinary proof · [working paper](../output/pdf/length.pdf)

Fix d≥3 and one binary non-erasing letter

    P x y = x A(x,y),       A(x,y) = y x x V₃ … V_d.

Write x⁰y=y, xⁱ⁺¹y=x (xⁱy), and likewise for yᵐx. Write L(U)=(y U) y. Allow arbitrary application trees V on x and y with no subtree x x or y y. Take h to be the largest tail height, with leaves of height zero. Use the following further tests.

* On each V use assignments X=(0,1) and Y=(1,0) to x,y. Combine two numbers 0,q to give q+1. For two numbers p,q with p>0 record (p,q) and give a star. Any star operand gives a star. Keep both subcomputations.
* M is the maximum of 0 and all max(p,q)−1 recorded for X. D is the maximum of 0 and all max(p,q)−2 recorded for Y.
* Require D≥1 and a tail **equal to** Lᵖ(yᴰx) with p≥1. If M>0 require at least one tail equal to (xᴹy) x, (xᵃy) (xᴹy) for 0≤a≤M, or Lᵖ(xᴹy) with p≥1. The two p need not agree.

**Theorem.** Uniformly in such a list and two finite nonempty closed applicative trees over its letter, full untyped βη conversion of their lambda translations is decidable.

In particular V₃=(y (y x)) y at d=3 gives D=1 and M=0. The new test permits arbitrary additional branches subject to the maxima. Indeed any list without the two forbidden subtrees can be extended to one passing these tests. Choose D and M larger than all its recorded entries and positive. Append L(yᴰx) and L(xᴹy). In the other assignment the first left or right pair already gives a star at (1,0). Thus each new tail realizes just its intended positive increase. This extension changes P. It is not a reduction of the old comparison to the new one.

The argument uses two different distances. A shortest path to a recognizable constant provides a way to cancel the effect of a repeated argument. Then a path restricted to left choices measures an index exactly. We can stop before expanding a large index even though each expansion would generate an even larger one.

## Values and equality

Use the syntax and first-matching product on [page 3 of the distance paper](../output/pdf/distance.pdf#page=3). Stacks are nᵢ. Nonstacks are rigid r with zero or more prefixes σ. Rigid forms are K(i,j) for i>0, J(r,b) for b any value, and unary Qⱼ(r), Zₖ(r) on rigid inputs. Identify Z₀ with Q₀. Prefixing a stack adds one to its index. Write Fᵢ=K(i,0) and Eⱼ=K(1,j) for j>0. Indices are natural.

    n₀ · b = σb                      r · b = J(r,b)
    nᵢ · nⱼ = σK(i,j)    (i>0)       σ^{k+1}r · n₀ = Zₖ(r)
    σr · nⱼ = Qⱼ(r)                 σa · b = a · A(a,b).

Evaluate all body applications with this product and each P as n₀. Let Hⱼ(r) apply A(n_t,−) from t=j−1 down to 0. Open names by

    K(i,j) → H_{i−1}(A(n_{i−1},nⱼ))
    Qⱼ(r)  → J(r,A(r,nⱼ))
    Zₖ(r)  → a · A(a,n₀)              (k>0, a=σᵏr).

**Products.** Every nonleaf in the body A contains both variables, since every bottom pair is mixed. For two nonstacks induct on the total prefix count. The last clause removes one prefix. In the smaller body products both leaf operands would be distinct variables, and a previously computed nonleaf is rigid. Thus all calls have smaller total count. The final product is also smaller. The result is rigid and no new name is introduced. Moreover in a nonstack applied to a nonstack the result is J with the stripped operator on the left. The last clause simply strips the prefixes in order.

Induct on j for both mixed orders. First compute nⱼ · b for any nonstack b. At zero prefix it. At positive j use A(n_{j−1},b). Each nonleaf is a nonstack by the preceding stage or the two-nonstack case. The first spine product b · n_{j−1} is rigid. Applying n_{j−1} to the rigid body gives one prefix on a rigid term. In particular nⱼ · r=σHⱼ(r).

Conversely a nonstack applied to nⱼ has rigid result. At zero use the direct clauses. At positive j induct on the prefix count of the nonstack. In the last clause evaluate A(a,nⱼ) bottom up. Every nonleaf is either rigid or one prefix on a rigid value. For a left stack this follows from the first half of this stage. With a right stack the operator is either the leaf a of lower count or a computed nonleaf, so the induction or a direct clause applies. The second spine product is rigid. The final product uses two nonstacks. Both mixed orders preserve exactly the literal K in the nonstack input. No product in these calculations opens a rigid name. Every occurrence of a constant is retained at least once since A uses both inputs.

**Rules.** For K at j>0 the second spine product is Q_{i−1}(K(j,i−1)). At j=0 it is σK(i,i−1), and the third product is rigid. A stack at the third position gives a unary name there, but then there is a fourth argument. Indeed the required D tail is a nonstack on every pair of stacks. Thus each K rule has root J. Every unary rule also has root J with the parameter on the left, by the product calculation. The hypotheses of the [value argument](../output/pdf/distance.pdf#page=4) hold. In particular substitution of rigid terms commutes with each product. No clause inspects a rigid interior. The representatives for K, Q and Z and the three exceptional product equations are unchanged. By [C121](../research/claims/C121.md) and that two-way argument, conversion on the inputs is finite congruence of their values under these rules. Use ≈ for this congruence.

We use the following form of projection. Equality is having a common finite reduct. The parallel diamond proof joins parameter steps in all copies and works even with one constant or one unary symbol left inert. At rigid roots that can expose J, open as needed then choose left or right. At a prefix remove it. Each choice preserves equality of the pair. If one root was made inert it can only equal a term with the very same inert root, since all other openings have root J. In the unary case the parameters can still reduce. A finite equality uses only finitely many symbols in all its instantiated terms. An address leading to a fresh symbol at its first visit therefore forces the same root at that address on the other side. Delete just its opening rule for this argument, leaving all other rules in force even if they mention that symbol. See [page 7](../output/pdf/distance.pdf#page=7).

## A finite region of constants

Choose b larger than all input indices and at least h+M+D+12. Allow i,j≤b in K(i,j). The exceptions are

    E_s   for b−M<s≤b,         F_i   for b−D<i≤b.

No other allowed root can introduce an outside constant, even with arbitrary unary symbols. For K the spine supplies K(j,i−1) at j>0 and K(i,i−1) at zero. The other constants are exactly the records in the tails at (i−1,j). When both are positive only bottom pairs record. At (0,0) stack answers within a tail have index at most h. When just one is positive, changing its index from one to n adds n−1 to every positive numerical answer and leaves zeros and stars unchanged. The zero leaf cannot be applied to another zero leaf. Thus E_s gives indices at most s+M and F_i for i>1 at most i+D. The unary rules add no K.

**Separation.** Every exceptional constant equals only itself among all terms over the allowed constants. Here is the proof, including the interactions between the two types.

At successive left positions of a rigid term record the stack index of the right child, or a star for a nonstack. Offset zero means the starting term. Each H layer A(n_t,v) for rigid v gives a length d block W_t, ending in t,t and elsewhere t for x and a star for every other tail. Only in these complete blocks each nonleaf uses the rigid v and hence gives a nonstack. In K(i,j) the complete blocks W₀ through W_{i−2} are followed by a short part of length d−1 for j>0 or d−2 for j=0. Read the tails in reverse order down to three or four respectively, then a star from the last spine calculation above. Next comes K(j,i−1) or K(i,i−1), respectively.

In the short part compute every displayed tail with **both** variables assigned stacks (i−1,j). This is a different test. For instance y x at F_i gives n_i, and x y at E_s gives n_{s+1}. When both assigned indices are positive all nonleaves give stars. With one positive and one zero, a numerical nonleaf is a chain applying the zero leaf one or more times around the positive leaf, since a pair of zero leaves is forbidden. Thus its index exceeds the positive one. At (0,0) a numerical nonleaf is between one and h. In particular only a zero leaf can supply a short-part zero. In particular from F_i with i>1 three constant transitions reach K(i−1,i−2). Every rigid term reaches F₁ by left choices since a positive second index decreases the sum at the next transition.

The [alignment lemma](../output/pdf/equations.pdf) applies to this sequence. For q≥h+8 every run W₀ through W_{q−2} in a constant sequence starts at a constant with first index at least q. To recall the check, its dth entry is zero followed by d(q−2) places free of zero. Inside W₀ an earlier zero repeats at the end. The later complete blocks have no zero. A zero in a short part repeats within 3d places on entering the next complete group, possibly via an E. If only E₁ or F₁ follows, the final large index cannot occur since every leaf assignment there is at most one and a tail adds at most h. At a true start with first index 2≤i<q the required entry i−1 at place di−1 is instead the last star of the positive short part, or a zero or star starting K(i,i−1) at zero. This proves alignment.

F_i begins a run of index i, meaning through W_{i−2}. Its next constant is K(i,i−1) at offset di−2. No later first index exceeds i. E_s has its corresponding run of index s at offset d−1 when it reaches F_s. Thus within either kind take the larger run to distinguish two exceptions. The two kinds differ since offset zero in E_s has first index one. A run of index greater than b anywhere excludes every exception.

Start at an exceptional F_i. Follow left through the H layers to the D tail at position t. Take di−t left choices and one right. Every earlier positive left offset is strictly before the next constant. It cannot equal any exceptional F, by alignment at that offset. To equal E_s would require a run of index s another d−1 places later. By alignment this would require a constant at a+d−1 for the current offset a. We have 0<a+d−1≤di+d−4<(di−2)+(di−1). The only constant strictly in this interval is K(i,i−1) at di−2. Thus any other location for the required run is impossible, including 3i−1 at d=t=3 and a=3i−3. Hence s≤i. The run of index i there also forces s≥i by alignment in E_s. The original positive offset must then be di−2−(d−1)=(i−1)d−1, the last entry i−2 of W_{i−2}. In E_i the first entry is a star, zero or at least i. Indeed its first tail under (0,i) can give only these alternatives. This rules out equality.

At the D position, yᴰx gives n_{i−1+D}. Its first wrap gives σF_{i+D}, a second gives Z₁(F_{i+D}), and later wraps add Q₀. If t≥4 this value v is the selected right argument. At t=3 the selected right child is A(K(i,i−1),v). Its left descent leads straight to F_{i+D}: the first product has stripped operator v on the left, and later operators are rigid. For t=d turn at the start of the short part. For t=3 turn at its last product, including the common endpoint d=t=3. In either case take the left choices or strip a prefix to reach F_{i+D}. All rigid terms after the right choice have a run of index i+D>b. Repeat from each larger F. On later jumps even before the right choice the next constant K(i,i−1) has first index greater than b. Thus the walk avoids every exception up to equality at all positive addresses.

For M=0 there are no exceptional E. Otherwise from exceptional E_s take d−t left choices and one right at the M position. Each earlier positive left offset is strictly before F_s. It cannot start a run of high index. The run of index s remaining before the next constant starts strictly inside the first short part of any E, so neither kind of exception can match. For (xᴹy) x the right choice gives σF_{s+M}. Continue by the preceding walk. For (xᵃy) (xᴹy) the choice gives σK(s+a,s+M). For Lᵖ(xᴹy) it gives Q_s(K(s,s+M)) followed in construction by p−1 applications of v ↦ Q_s(H_s(v)). Its only literal constant is that K. Other siblings have been discarded.

In the last two cases the selected constant has second index j>b. Left descent through any rigid subterm of the selected argument reaches that constant and then a constant of first index j. Descend from K(i,j) for i>1 to K(i−1,j) using an occurrence of x y in the chosen M tail. Such an occurrence exists since M>0. All literal heads along this descent are K(j,i−1) or K(i−1,j), the latter passing next to K(j,i−2). At E_j repeat the same positive jump. In that definition every literal constant has first index at least j. Thus the long run excludes all exceptions at every subsequent rigid term. A prefix differs in sort. Literal references are accessible by child choices and prefix removal, using the left child for a unary parameter.

Each walk reaches unbounded constants. Project a proposed finite equality to a fresh one on it. From any term over allowed constants this requires opening an exception. A positive address contradicts avoidance and the initial address forces the same exception by pairwise distinction.

## Left length over one parameter

Until the first exception, child choices and prefix removal keep all constants allowed. Every nonstack reaches an exception. Go left to F₁, stopping early on any exception, then use the D tail to reach F_{1+D} and repeat until crossing b−D. The same formula works at i=1. Thus breadth-first search computes the shortest distance δ to an exception on all these nonstacks, without any bound yet on unary names. Projection and the separation just proved make δ invariant under ≈.

Use formal contexts over a rigid hole z, stacks, J, Q, Z and prefixes, with no literal K. For any allowed rigid r,

    δ(C[r]) = w(C) + δ(r)

on nonstack contexts C. Use weight zero at the hole, add one at a name or prefix and add one to the minimum nonstack child weight at J. This is [Lemma 5](../output/pdf/distance.pdf#page=9). The proof needs no bound on the names. In particular opening a name never introduces a K and leads left to its parameter. Every way to a target must first enter an undisturbed copy of the hole. Hence a name adds exactly one. Every rigid subcontext contains the hole on its left descent. This follows by following proper subterms, taking the operator of J or the parameter of a name. The induction at J uses min(u+a,v+a)=min(u,v)+a to include all copies.

Define ℓ(C) for a rigid context to be the number of left choices to its hole. Thus ℓ(z)=0 and each J or name adds one to the length of its operator or parameter. Use the length of the stripped context for a nonstack with prefixes. For a duplicated hole count only the occurrence reached by taking the operator at J and the parameter at each unary name. This is a number on the **context**, even if its parameter has its own endless left path.

**Relative length lemma.** If C[r]≈T[r] for two rigid contexts then ℓ(C)=ℓ(T). Otherwise follow the shorter number of left choices. Projection equates r with a nontrivial context on r. This contradicts the strictly positive weight of that context. This step does not require r to be an atom or normal form.

For any k>0 the right child of Zₖ(z) has length

    λ(k)=d(k+1)−1.

Indeed put a=σᵏz, c_k=A(a,n₀) and c_i=A(σⁱz,c_{i+1}) for i=k−1,…,0. Opening gives J(z,c₀). The first two products in c_k are σa and a · A(a,a), the latter a J with left child z. The other d−2 products append literal arguments. Thus ℓ(c_k)=d−1 and each earlier c_i adds d since its initial operator is rigid. At Q₀ the analogous length is d−1 by taking a=z.

For any rigid context U other than the hole, expose J with left and right contexts U_l and U_r. If U[r]≈Z_m(v) for m>0 then v≈U_l[r]. Thus by congruence U_r[r] equals the right child of Z_m(U_l[r]). It must be rigid. Left lengths add under composition, by following the first parameter then the second. The relative length lemma now forces

    ℓ(U_r) = ℓ(U_l) + λ(m).                                         (1)

In particular two positive names on possibly different parameters can be equal only at the same index and on equal parameters.

## Leaving high unary rules closed

We now bound the alphabet needed for comparison. Take j₀ at least the maximal Q subscript in the input values and all allowed nonexceptional K definitions. Choose n at least the maximal Z subscript in those same terms and greater than h+D+3. Allow Qⱼ through j₀ and Zₖ through n, marking the names Zₖ with n−D<k≤n exceptional.

**Symbol bounds.** On a formal rigid hole no Qⱼ rule creates a Q above j or a positive Z above h. Here are details for arbitrary tails. For t>0 applying n_t to an input of at most one prefix uses A(n_{t−1},−). If the stack in this body is positive, each nonstack subvalue has at most one prefix, by induction from the leaves. New calls with right stack use the rigid or one-prefix clauses. New calls with left stack use the smaller stack index and satisfy the same induction bound. If the stack is n₀, a nonstack can have at most h+1 prefixes inside a tail, since each comes from the input or a left n₀ along a chain. A right n₀ therefore introduces at most Z_h. The spine starts by applying the given nonstack to the stack, then a rigid term to that stack. The remaining n_{t−1} is applied to a rigid body. This proves by induction on t the bounds Q below t and positive Z at most h for this mixed product. In A(z,nⱼ) the same analysis with stack on the other side gives Q at most j and positive Z at most h. At j=0 its first two spine products are σz and J(z,A(z,z)), creating no large name.

For Zₖ(z) every name introduced outside the parameter arises in c_k. The other layers use two nonstacks only. In the tails at x=σᵏz and y=n₀, the only stack is the leaf y. A prefix chain either begins at a previously rigid nonleaf, with at most h added prefixes, or is yᵘx giving k+u prefixes. In a right application to y, the former kind gives a subscript at most h. In the latter case the subtree (yᵘx) y records (1+u,0) under Y. Thus k+u−1≤k+D. Only the marked symbols can leave the allowed alphabet.

**Separation at high Z.** For a marked Zₖ(r) and any different allowed root, equality is impossible unless that root is the very same unary symbol, in which case compare parameters. To prove this, follow the address

    right, then dk+d−t left choices, then right, then p−1 left choices

where the D tail is Lᵖ(yᴰx) at position t. The address goes through the c_i to that tail in c_k. Its value is Q₀^{p−1}(Z_{k+D}(r)), by prefixing k+D+1 times in total before the application to n₀. The endpoint is Z_{k+D}(r). Repeat this walk indefinitely. The parameter never changes.

No rigid term strictly between these successive Z roots can equal a marked name on any parameter. In a complete layer c_i with i<k, the left child at each visit has length at least ℓ(c_{i+1}). A rigid right child has length at most ℓ(c_{i+1})+h. Indeed every application of two nonstacks adds exactly one to the stripped left length, regardless of the operator prefix count. The two leaves have stripped lengths zero and ℓ(c_{i+1}). In the final c_k we stop before the second product. A rigid right tail has length at most h, by the same induction. Here n₀ on the left adds a prefix without changing stripped length. On the right it gives J or a name, adding just one to stripped left length. No other stack occurs. Hence equation (1) is impossible at all these positions. At an intervening Q₀ the difference is d−1, also too small. At the later Z roots the index is above n. Every visited root is rigid and nonconstant, and has only allowed K inside it. Hence none equals an exceptional K either.

Take a fresh later positive Z symbol on this walk absent from a proposed equality proof. Omit its rule, project to that address, and compare roots. From an allowed term the first departure must open an exceptional K or a marked Z. The former is impossible throughout. At a positive address the latter contradicts the preceding inequalities. Thus the initial root itself is marked. Equation (1) and left projection give exactly the same subscript and equal parameters.

## Decision

Apply the [finite comparison](../output/pdf/distance.pdf#page=10), with both kinds of exception test. Use the input values, allowed constants and the definitions of nonexceptional constants, closed under subterms, as bases. Add the finitely many literal stacks of the allowed unary definitions. Use a frame per allowed unary symbol including marked ones, a nonstack prefix, and each J-rooted subcontext of each permitted formal unary opening. A marked name never opens. The only continuing move at such a name is a comparison of matching parameters by popping. This is a top move even if the other side is a base. An exception K only matches itself and ends the comparison.

The rest of the rules are unchanged. Compare stacks literally, reject mismatched sorts, strip common prefixes, accept identical constants, compare parameters of matching unary symbols, otherwise expose J on both sides and require both child comparisons. Use full common reduct size as the proof cost, even though the algorithm leaves the marked rules closed. For matching parameters a common reduct either keeps the symbol or has a common reduct of the parameters on its left. Every forced split has a common reduct with root J. Opening first and repeating all earlier parameter steps in every copy proves strict decrease in each requested child. These facts also prove both directions of each rule using projection and congruence.

The distance adds positively on every frame, including a marked one. With two nonempty lists the formal child replacement depends only on those two frames and the chosen side of the split. Its encoding has an empty list at the hole, a single frame at J, and prepends a frame at a name or prefix. Thus the unexamined suffix represents all copies of the parameter. A stack child terminates. The argument of [Lemma 6](../output/pdf/distance.pdf#page=11) therefore applies without any tests on the stored parameter. Let B be the largest finite base distance, W the maximum of zero, replacement weights and nonstack successor distances from a single base, and N the number of ordered pairs of frames. Reject unequal distances on nonstacks, a repeated description pair on a branch or a distance above max(B,δ₀)+NW for the common initial distance δ₀. Stacks terminate immediately. By [the bound on page 2](../output/pdf/distance.pdf#page=2), on a true branch none of these rejections can occur. The remaining descriptions have bounded list length and form a finite set. Finite branching now proves termination. Apply the conversion argument above.

The [abstract bound and replay](../research/claims/C136.md) are Lean results. The application here is ordinary. Without an exposed maximal D tail the chosen walk may need to enter another application inside a tail. The right length at such an application is not bounded by the estimate for the outer spine. For instance in x ((y (y x)) y) at x=σᵏz, y=n₀, stripping k prefixes against Z_{k+1}(z) gives J with left z and right length dk+1. For d≥3 this is still impossible modulo d. In x (((y (y x)) y) x) at d=3 the gap is exactly 3k+2. [Page 12](../output/pdf/length.pdf#page=12) separates the next children by sort. A general exclusion is needed. This is a boundary of the argument. [Q005](../research/questions/Q005.md) remains open.
