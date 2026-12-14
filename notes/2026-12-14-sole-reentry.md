# When the new request has the same index

14 December 2026 · [A287](../research/approaches/A287.md) · ordinary proof after [independent review](../reviews/sole-reentry.md)

Let T₀=x and T_{p+1}=(y T_p) y. Take d≥3 and choose each V₃ through V_d from x, y and T_p for arbitrary p≥1. Use one binary letter

    P x y = x A(x,y),           A(x,y)=y x x V₃ … V_d.

**Theorem.** There is a uniform decision for unrestricted untyped βη conversion between any two finite nonempty application trees over this P.

The [earlier paper](../output/pdf/requests.pdf) treats p≤1. Assume at least one p≥2. Even T₂ puts a request of index j inside the parameter of another request at j. Instead of decreasing the index, measure the shortest path to a prefix. It is finite for every fixed rigid value in this family. Every new outer layer delays it. Hence an infinite branch would have a suffix where **both** layer counts stay positive. Only on such a suffix can we safely repeat a segment. Two independent counters with unrestricted tests at zero would not justify this step.

## Values

Use the stack, rigid and prefix syntax of [the paper](../paper/requests.tex), including Q₀=Z₀, Qⱼ=Yⱼ for j>0. The values are finite terms. Stacks are nᵢ. Other values are σᵏr with k≥0 and r rigid. Rigid terms are constants K(i,j) for i>0, unary Qⱼ(r), Zₖ(r) for k>0, and J(r,b) for any value b. Set σnᵢ=n_{i+1}. Use the first matching clause for a product.

    n₀ · b = σb                      r · b = J(r,b)
    nᵢ · nⱼ = σK(i,j)    (i>0)       σ^{k+1}r · n₀ = Zₖ(r)
    σr · nⱼ = Qⱼ(r)                 σa · b = a · A(a,b)

A word starts with value n₀ at each P. All body applications use this product. For rigid r let Hⱼ(r) apply A(n_t,−) to r for t=j−1,…,0 in order. Open names by the three rules

    K(i,j) → H_{i−1}(A(n_{i−1},nⱼ))
    Zₖ(r)  → a · A(a,n₀)                    (k>0, a=σᵏr)
    Qⱼ(r)  → J(r,A(r,nⱼ)).

**Product check.** Two nonstacks give a rigid result built without new names. Induct on total prefix count. The last clause removes one prefix, and every bottom pair in the body uses both variables, even for T_p. Every nonleaf already evaluated is rigid. Thus in each product used for the body and at the end the count is smaller. On two rigid inputs every application is just J.

Induct on j for both mixed orders. For nⱼ · b with b nonstack, zero adds a prefix. At j>0 the body begins with b · n_{j−1}, rigid at the previous stage. Each T₁ is then rigid and each further wrapping uses two nonstacks twice. Therefore A(n_{j−1},b) is rigid. The last product gives one prefix on a rigid term. In particular nⱼ · r=σHⱼ(r) for rigid r. On such an input Hⱼ introduces only J and stacks. Indeed each T_p(n_t,r) uses the rigid operator r and then J throughout.

For a nonstack applied to nⱼ, use the direct clauses for a rigid operator, j=0 or one prefix. Otherwise write the operator as σa. In A(a,nⱼ), the first product nⱼ · a gives one prefix on a rigid term, so the next product with a is rigid. T₁ gives a Qⱼ on the rigid term. Each further wrapping takes rigid v to

    Cⱼ(v)=Qⱼ(Hⱼ(v)),

since nⱼ · v=σHⱼ(v). Finally a acts on the rigid body. No mixed case combines two stacks. The K present in a mixed product are precisely those of its nonstack input, since both arguments survive and no mixed step creates K.

**Constant check.** Put Fᵢ=K(i,0). At j>0 the first two spine products give σK(j,i−1) and Q_{i−1}(K(j,i−1)). T₁ gives Qⱼ(K(j,i−1)) and all further wrappings apply Cⱼ. Thus K(j,i−1) is the only literal constant in the definition. At zero the first two products give nᵢ and σK(i,i−1). Here T₁ gives σFᵢ, T₂ gives Z₁(Fᵢ) and T_p for p≥2 gives Q₀^{p−2}(Z₁(Fᵢ)). The constants are K(i,i−1) and Fᵢ. The third product is rigid, and if its argument is a leaf there is a fourth since some T_p occurs. Thus every rule has root J. The left child for a Q or a Z is the parameter, since for a positive Z the outer applications strip each operator prefix against a nonstack. For K(i,j) following left children through the complete H layers and remaining spine reaches K(j,i−1) at j>0 and K(i,i−1) at zero. This uses the third product in the latter case.

**Exactness.** As in the value and projection lemmas of the earlier paper, finite congruence ≈ under the rules is exactly conversion on evaluated inputs. For clarity the hypotheses are as follows. The [transfer](../research/claims/C121.md) holds since there are d>0 arguments after y. Substitution for a rigid parameter commutes with the product by induction in evaluation order. No clause inspects a rigid interior. The rules give (σa) · b ≈ a · A(a,b) even for the exceptional clauses. Product congruence follows by the same induction, so weak contractions preserve ≈. Conversely represent nᵢ by Sᵢ=PⁱP, J by application, σ by prefixing P, Qⱼ(r) by (P r) Sⱼ and Zₖ(r) by (P^{k+1}r) P on representatives. Put h₀(w)=w and h_{i+1}(w)=hᵢ(A(Sᵢ,w)). Represent K(i,j) by hᵢ(Sⱼ). Since Sᵢ w converts to P hᵢ(w), induction makes the product represent application. Each rule preserves conversion. For K prefix both sides and then cancel P by the transfer.

The rules give confluence. In a parallel step reduce arguments and optionally open the original root. To join two such steps, join the arguments by induction, opening on both sides if either opened. Repeat argument joins in all copies. This diamond gives a common finite reduct for every finite equality. Thus rigid equality is equivalent to equality of both children after exposing J. Write L,R for those children. A prefix can be stripped from both sides. Stack indices and sorts are invariant.

## A distance that synchronizes the lists

For a rigid value v, define δ(v) to be the shortest number of child choices L,R from v to a positive nonstack prefix σu. All earlier terms must be rigid. A stack stops that path unsuccessfully. This distance is invariant under ≈ by projection. We first prove it is finite, so a breadth-first search computes it.

Every rigid term reaches F₁ by left children. A J, Q or Z passes to a proper subterm. At a constant use the transitions just proved. Positive second indices decrease the index sum, and from Fᵢ with i>1 three transitions reach K(i−1,i−2).

In the definition of F₁, choose a tail T_p with p≥2. It supplies Q₀^{p−2}(Z₁(F₁)). At position four or later it is a literal right argument. At position three the accumulated operator σF₁ on that rigid value v gives J(F₁,A(F₁,v)). The body starts at v as a rigid operator. Thus v is accessible there too. Following L through the Q₀ names reaches Z₁(F₁). To see a prefix from Z₁(r), write a=σr and b=A(a,n₀). Its opening is J(r,A(r,b)), where b is rigid. The first two products in b are σa and

    (σa) · a = a · A(a,a) = J(r,A(r,A(a,a))).

In A(a,a) the first product a · a is rigid, so the second places a on the right unchanged. The later products have rigid operators. Descending through the displayed J's therefore reaches the prefix a. This proves finiteness, including d=3.

For a formal rigid variable z, the rule for Qⱼ(z) is J(z,Gⱼ(z)). Write u=Hⱼ(z). In Gⱼ=A(z,nⱼ) the first two products are σu and J(u,A(u,z)). Each tail supplies z, nⱼ or Cⱼᵖ(z). Thus Gⱼ is a finite context of J, stacks, Qⱼ and z alone. There are no literal constants K, positive Z or prefixes. Each rigid subcontext contains z on its left side, counting the parameter as the left child at Q.

Consequently

    δ(Qⱼ(v)) = 1 + δ(v).

The left choice proves the upper bound. For the other direction any finite path reaching a prefix must first enter a copy of v. While outside v it is in a context of the same grammar, since every Q opening preserves that grammar. A stack cannot lead to a prefix. The initial Q costs at least one choice. This argument does not assume termination of the Q openings.

For every rigid context D in the grammar put w(z)=0. A Q adds one to the weight of its parameter. A J adds one to the minimum of the children's weights, ignoring a stack right child. Induction now gives

    δ(D[v]) = w(D) + δ(v).

In particular every nontrivial rigid context has strictly positive weight. The relevant property is an exact distance to a visible prefix, not an estimate on the printed size of the term.

## Finite descriptions of the two sides

Take the finite set of constants reached from those in the two inputs by the table above. For example, for j>0 use max(i−1,j)≤b and for Fᵢ use i≤b, with b above all initial indices. Close the two values, the allowed constants and their definitions under subterms and opening positive Z at the root. This gives a finite set S. In fact at a=σᵏr with k>0 the expression T₁(a,n₀) gives Zₖ(r) and T_p(a,n₀) gives Q₀^{p−1}(Zₖ(r)). The other products in this Z rule introduce no names. There is no new positive Z on a different parameter. Do not open Q when forming S.

A side of the comparison starts in S. Represent a rigid value by a base from S and a list of frames, outermost first. Use the finitely many Q indices in S. At each such index include the frame Qⱼ(z) and as further frames all J-rooted subcontexts of Gⱼ(z) containing z. There are only finitely many frames because these are the literal subcontexts of finitely many finite expressions. A subcontext with a Q at its root is read as a Q frame followed by the frames of its argument. The hole alone uses the empty list. A J-rooted subcontext requires just its one frame. The stacks occurring in the contexts can be included in S.

* For an empty list use the base tree. At J and at an opened K or positive Z the children are in S. Opening Qⱼ(v) gives v and Gⱼ(v), both represented over v in S. The immediate parameter of a name in S is also in S.
* With a top J frame, replace it by the frames for the chosen child, retaining the rest of the list. If that child is a stack, the side becomes the stack itself.
* With a top Qⱼ frame, taking the parameter or the left child pops the frame. The right child replaces it by the frames of Gⱼ(z). No operation on a nonempty list of rigid frames needs to read the next frame.

**Nonrigid values.** Represent every nonrigid value by itself with an empty list. These values always belong to S. Initially this holds by construction. From a base, stripping a prefix, taking a subterm or opening K or positive Z stays in S. The two children of an exposed Q are rigid. In a nonempty list each frame is rigid. Its children are rigid too except when a J frame supplies one of the finitely many literal stacks already added to S. In particular no positive prefix can be introduced by such a frame. This induction covers every nonrigid visit and bounds both prefix counts and stack indices there.

Every transition decodes to exactly the indicated subterm or child. Do not simplify a nonempty list to a base even if they happen to represent the same tree. The distance of a rigid side is its base distance plus the sum of the frame weights. There are only finitely many descriptions of bounded distance.

A tempting simplification is to store just the number of consecutive Cⱼ. This overlooks a return through the parameter. At a pending Cⱼ(v)=Qⱼ(Hⱼ(v)), taking the path to a T_p produces Cⱼᵖ(Hⱼ(v)). This can put Hⱼ between two runs of Cⱼ. The ordered list retains the intervening context.

## The comparison and its stopping rule

Use a comparison tree. The following basic rules are deterministic, requiring both children at a split.

1. Reject a mismatch between stack, positive prefix and rigid sorts. Compare stacks by index. Strip one prefix from two positive prefixes.
2. For identical K constants accept. At two Q with the same subscript or two positive Z with the same subscript compare parameters. For all remaining rigid pairs expose the two J roots and compare corresponding children.

These basic rules are exact as equations on truth values, by projection and congruence. On a true pair every requested child has strictly smaller minimum node count of a common finite reduct. Indeed an opening with a split is required only when a common reduct must have root J. If an argument was reduced before opening, open first and repeat the reduction in every copy. Project to the appropriate child. For matching unary names either a common reduct still has that name, or its left child after opening is a common reduct of the parameters. A prefix also projects. In particular there cannot be an infinite path of basic calls from a true pair. Use no general early identity test in these rules.

Add three rejections, taking the history separately on each branch.

* Reject unequal rigid distances.
* Reject a repeated ordered pair of descriptions.
* At two nonempty lists, reject if an earlier pair on this branch also had two nonempty lists with the same respective top frames, and every pair from there through the present pair is rigid with equal distances on the two sides, never below the distance at that earlier pair.

**Why the last rejection works.** The segment between the two visits is nonempty. Set aside the two tails below the earlier top frames. On either side the distance of this tail, with its original base, is strictly smaller than the starting distance. The segment cannot first expose that tail, since this would violate the lower bound. It cannot drop the entire list for a stack either. Therefore all its transitions depend only on the two starting top frames and the frames produced above the untouched tails. The same choices of children are possible from the later pair, which again starts with the same two top frames. Repeating the segment forever gives an infinite path of **basic** calls. The extra rejection tests need not be repeatable. This proves inequality by strict decrease on true pairs. In particular the argument does not use an order comparison of two counters across intervening tests at zero.

**Termination.** Suppose an infinite path survives. If a nonrigid side occurs infinitely often, the simultaneous sort tests force a pair of bases from finite S infinitely often, contradicting repetition. Otherwise the common rigid distance tends to infinity, since a bounded distance allows only finitely many descriptions. Eventually both lists are nonempty and all pairs are rigid. There are infinitely many positions whose distance is no greater than every later distance. For example, repeatedly take a position of minimum distance in the remaining infinite suffix and continue strictly after it. Two of these positions have the same two top frames. The last rejection applies. This contradiction proves termination by finite branching. The basic rules and sound rejections now decide ≈, hence full conversion.

## Scope

The argument depends on two finite checks made here for the grammar T_p. Every constant reaches an observable prefix, and each Gⱼ is built from J, stacks, Q and its rigid variable without an added prefix. The second condition makes the distance additive. For (y (x y)) y, H₁(z) already introduces σz. The distance proof does not apply directly. The general [single-letter problem](../research/questions/Q005.md) remains open. [C121](../research/claims/C121.md) is the Lean transfer result. The arguments above have no formal verification.
