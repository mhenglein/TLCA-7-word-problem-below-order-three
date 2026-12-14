# A short path to a large marker

14 December 2026 · [A257](../research/approaches/A257.md) · ordinary argument

**Theorem.** Fix d≥3 and one letter

    P x y = x (y x x V₃ … V_d).

Suppose no tail V contains x x, y y, or (y U) y as a subtree. There is an algorithm, uniform in this list, deciding full untyped βη conversion of any two closed P-trees.

There is **no numerical test** on the tails in this statement. In particular the maximal record may be hidden behind any number of other records. An example is V₃=(y x) (y (x (x y))). The second record, not the first, allows the increase by two.

The idea is to separate two time scales. From an exit of index b we can get to its largest new positive level in a number of child choices linear in b. Before another increase, a number of choices quadratic in b is needed. To use this disparity for equality, we must also rule out a finite expression in smaller markers denoting the larger marker. This is where we use positions along the left spine.

## Ingredients and notation

Use the [raw product](2026-12-14-sole-raw-values.md) to evaluate the inputs. The equivalence with finite ground congruence uses only the subtree exclusions. In particular this step includes [the full conversion theorem](../formal/FrontierResearch/SolePrefix.lean#L148). We work with K(i,j)=W(i,j), where i≥1, j≥0. The definitions have constructor J at the root. Equality below is their full **finite** congruence. Each g in D is a rigid value with zero or more σ prefixes. Write n_i for the ith stack. Follow [the earlier cut](2026-12-14-sole-earlier.md) for the following notation.

* A positive marker has j>0 and weight max(i−1,j). E_b=K(1,b) for b>0. Write Fₖ=K(k+1,0), of weight k. L is the maximum tail height.
* X and Y are the records at (x,y)=(0,1) and (1,0), respectively. Let A be the maximum of zero and all w(p,q)−1 in X with q>0. Define H in the same way from Y. Let C be the maximum of −1 and all p−2 at records (p,0) in X. Write Δ=max(A,C+H) for the jump called J in the earlier cut.
* If x y never occurs, or Δ≤1, the earlier proof applies. Assume x y occurs and Δ≥2 henceforth.

Recall the complete successor calculation. Successors are **literal** markers of the defining tree.

1. At K(i,j) with i≥2 and j>0 the successors are K(j,i−1) and K(i−1,j). They can coincide.
2. At E_b, zero-column successors have largest index b+C and smallest index at least b−1. The positive successors are K(p+b−1,q+b−1) from X with q>0.
3. At Fₖ with k>0 the positive successors are K(k+1,k) and the shifts K(p+k−1,q+k−1) from Y with q>0. Their largest weight is k+H. The only possible zero-column successor is F_{k−1}.

From E_b, b≥2, there is therefore a route in one or two successor transitions to a positive K of weight b+Δ. Use an attaining X record if A=Δ. Otherwise first use F_{b+C} and then an attaining positive successor. Call this the **jump** from E_b.

A walk opens a marker or descends to one child. Only choosing a child increases the length of its address. We will use the [projection and address argument](2026-12-14-sole-route.md#a-rule-for-finite-congruence). If two terms are equal, a walk through one can be matched at each successive child address in the other, with equal current terms. Open a marker at the current root if necessary. The claim follows by projecting common reducts at constructor roots. This does not assert that the same marker occurs on the other side. An address reaching z allows root openings along the way. In particular if a opens to J(z,n₀), the address of its first child already reaches z from a. The [projection lemma](../output/pdf/equations.pdf#page=6) defines the operation recursively and proves literal address preservation when a finite proof omits the equation of z.

## 1. What cannot be built with low markers

Read the left spine as in [the observation calculation](2026-12-14-sole-route.md#what-a-left-spine-reveals). Record the right child's index for a stack, a star otherwise. For a positive or zero-column marker K(i,j), the blocks at this marker are

    U₀ … U_{i−2} and one short block.

U_r has d entries, all stars or r, ending in r,r. The short block ends in a star. It has length d−1 if j>0, followed by K(j,i−1), and length d−2 if j=0, followed by K(i,i−1). Continue indefinitely. All observations are invariant under equality. In particular a rigid nonmarker gives some positive number of entries followed by the sequence of its head marker.

**Alignment.** For v≥L+6, an occurrence of U₀ … U_{v−2} anywhere in a marker sequence starts at the beginning of the blocks for some marker whose first index is at least v.

Indeed, the dth entry of this string is zero and the next d(v−2) entries have no zero. That zero must end an actual U₀. A zero earlier in U₀ is followed by its final zero. A zero in a short block must be followed within 3d places by the end of the next U₀, except on entering the final small cycle. Let r<d count entries left in the short block and let K(a,b) be the next marker on this spine. For a≥2 another zero comes after r+d entries. For a=1 and b≥2 that marker contributes d−1 entries before K(b,0), hence another zero comes after r+(d−1)+d<3d entries. This exhausts the possibilities except E₁ and F₀. In those two cases the sequence continues with F₀ forever. From E₁ or F₀ every numerical entry is at most L+1, so the string could not end there in v−2. This also excludes any zero already in the cycle. Thus the start is aligned. If the actual first index i were smaller than v, the candidate U_{i−1} would need entry i−1 at position (d·i)−1. Instead the positive final block ends there in a star. In the zero-column case the next marker K(i,i−1) starts there with U₀, which has no entry i−1 for i≥2. This proves alignment.

Take h≥L+8. Call a marker low at h if on its entire left-spine succession of markers

* every first index is ≤h, and only the initial one can equal h,
* F_{h−1} never occurs,
* when C=−1, F_{h−2} never occurs either.

We need three consequences.

* A rigid tree with head marker K(i,j) where i>h or j≥h cannot equal a low marker. For i>h the observation contains a complete run through U_{h−1}. For j≥h a run through U_{h−2} starts strictly after the beginning, at the next marker. Both contradict alignment.
* A rigid **nonmarker** with head of first index h cannot equal a low marker either. The run through U_{h−2} starts at positive offset.
* A rigid tree with head F_{h−1}, or F_{h−2} if C=−1, cannot equal a low marker. For F_{i−1} at issue, the run through U_{i−2} occurs twice, with starts exactly (d·i)−2 apart. Indeed the next marker is K(i,i−1). Both starts must be aligned. A marker with first index at least i occupies at least (d·i)−2 places, with equality only at F_{i−1}. Thus that very marker must occur in the low succession, a contradiction.

**Separation at level h.** A positive marker of weight h is unequal to every finite tree in which each literal marker constant is low at h.

We exhibit an infinite walk from the former along which no visited tree is equal to any low marker. It takes infinitely many child steps. Suppose a finite tree with only low markers were equal to the starting marker by a finite proof. On the walk choose a later marker z outside that tree whose definition the proof omits. Such a choice exists since the walk below visits unbounded weights. By [address preservation](2026-12-14-sole-route.md#a-rule-for-finite-congruence) the finite tree can reach z at the same address. Split the address as pq just before the first opening in that tree. There must be one since child choices alone never introduce z. The prefix p leads to a literal marker of the tree. In the original walk the same prefix leads to an equal tree just after its last choice, or to the starting tree if p is empty. This follows by induction on the number of child choices, using that each root opening preserves equality. This equates a visited tree to a low marker, which will be impossible.

Start from a positive K(i,j) of weight h. If j<h, first follow its left spine to K(j,h). The starting marker has first index h+1. The intervening rigid nodes have head of second index h. Now at K(a,h), a≥2, choose any occurrence of K(a−1,h) in its definition. Every rigid nonmarker on the way has head K(a−1,h) or K(h,a−1), so passes one of the first two tests. The selected marker itself has second index h. A σ prefix on a member of D cannot equal a rigid marker. Thus we can reach E_h without matching any low marker.

From E_u with u≥h take the jump to a positive marker of weight u+Δ, without any first-record condition. Every head in W(1,u) has first index at least u. Hence every intervening rigid nonmarker passes the tests. In particular the initial head at u=h is F_{h−1}. Its first index h alone would not separate this literal marker, but the two aligned runs for F_{h−1} do. If the intermediate F_{u+C} is used, put k=u+C≥h−1. This literal marker has first index greater than h or is the excluded F_{h−1}. In W(k+1,0), the initial successor has first index k+1. The other successors have first index at least k. Only k=h−1 needs inspection. This forces C=−1. A record giving first index k then has p=1. If q>0 then q≥2, since (1,1) would require x x in the Y run. Its shifted second index is at least h. If q=0 the right child is y. A numerical application on the left would begin with y and violate the (y U) y exclusion. Thus the only zero-column Y record is (1,0), giving exactly the excluded F_{h−2}. Thus again no rigid nonmarker on the chosen path can match a low marker. The target positive marker has weight above h. From it descend to E_{u+Δ} as before. All subsequent jumps and descents pass the same tests relative to h. This establishes separation.

## 2. How far a short walk can go

The constants below are deliberately loose. Put

    T = 16(d+L+4)²,       N ≥ 1000(T+L+Δ+1)².

The cost of a walk is its address length in constructors J and σ. Sort inclusions have cost zero. Use these same conventions on both sides of a projected equality.

**Upper bound.** For N<b≤N+2·Δ the jump can be realized at cost at most T·N.

Here is a bound on the depth of a chosen marker from either operand in the result of a product.

* From a nonstack left operand its rigid part stays on the left, under one new J. Stripping any prefixes on that operand does not add to the cost.
* If the right operand is a nonstack v, its rigid part survives in A(a,v) under d left-spine nodes. Indeed v applied to a gives one J on its rigid part and the remaining d−1 applications give one J each. Thus with left operand n_i the added depth is at most di+1, by induction on i, counting the last σ. With a nonstack on the left having k prefixes the added depth is at most dk+1 by induction on k, counting the last J.

In a jump all stack indices supplied to a definition are at most b+Δ, and numerical answers inside a tail are at most b+Δ+L. A nonstack computed there has at most L+1 prefixes. A new marker appears at depth one when two stacks are multiplied with a positive left index. From its place of creation through a defining expression there are at most L+d+2 enclosing applications, counting the final stack product. Removing its prefix does not increase depth. In each of the at most two definitions a required occurrence can thus be chosen at depth at most

    1 + (L+d+2) · (d(b+Δ+L+2)+1).

Even on the route via F the total is at most twice this expression. Indeed b+Δ+L+2≤2N and L+d+2<d+L+4, so

    2(1 + (L+d+2) · (d(b+Δ+L+2)+1)) ≤ T·N.

This bounds the length of one path, even through a nested right child. It gives no small bound on computation time.

**Lower bound.** Let N<c<b≤N+2·Δ and h=b+Δ. No walk from E_c of cost at most 2·T·N can end at a tree equal to a positive marker of weight h.

Consider a literal walk, and the tree it reaches. Until another E is reached, every zero-column marker Fₖ has k≤c+C and every positive marker has weight ≤c+Δ≤h−1. This follows directly from the successor list. At a positive marker with both inputs positive the weight never increases. A zero column can only give another smaller zero column or a positive marker of weight at most c+C+H.

**Depth of every occurrence.** Every literal marker of W(i,j) lies at depth at least i−1. The innermost value A(n_{i−1},n_j) is rigid. No bound is needed on the depths inside this initial value, even for a marker just created in its last tail. The outer stack calculation then applies i−1 layers v ↦ A(n_t,v), in order t=i−2,…,0, and adds a final prefix which is removed in W.

For one layer, replace its entire rigid input v by a single fresh rigid constant z. The calculation on z and n_t creates no other marker by the mixed product lemma. Substitution z ↦ v commutes with every intermediate product. Prove this by induction on the product calculation. Substitution preserves categories, prefix counts and prefixed predecessors. The prefix and J clauses commute literally, and the clause creating a marker from stacks uses only indices. In the remaining clause apply induction to the subproducts in A in their evaluation order and then to the final application. This includes any nested tail. The output of the layer has a new J at its root because the first application with left input z gives J and the spine stays rigid. Hence every occurrence of z is strictly below that root. Substituting v puts every marker into an intact copy at least one level deeper. Iterating proves the claim, including all off-path copies. Stripping the final prefix only undoes the last prefix introduced by the zero stack.

**Length of the delay.** Put m(Fₖ)=k and m(K(i,j))=min(i−1,j) at positive markers. Every first successor from E_c has m≥N. Indeed c≥N+1, each F index is at least c−1 and the other records shift p,q≥1 by c−1. As long as m≥2, each further transition decreases this lower bound by at most one.

* From Fₖ the zero index can fall by one. The main positive successor gives m=k. The other positive successors have p+k−2≥k−1 and q+k−1≥k.
* From a positive pair the two possibilities for (first index minus one, second index) are (i−2,j) and (j−1,i−1).

Thus all endpoints of the next floor(N/2) transitions have m≥N/3. None can be E, which has m=0. Each such transition costs at least N/3 by the occurrence bound. Since floor(N/2)·N/3>2·T·N, the walk after the first transition makes strictly fewer than floor(N/2) further transitions. These estimates cover **all literal markers** in the reached finite tree. If the initial marker is unopened it is E_c. Otherwise each literal marker there is the last marker visited or a successor of the last marker opened. Indeed if the last opening was followed by choices p, every literal marker at q in the endpoint is at pq in that one definition. This adds at most one transition regardless of the length of q.

We check the low-marker conditions on that final tree. The unopened initial E_c has first successor F_{c−1}, well below F_{h−2}. On the left spine of any positive marker of weight ≤h−1, only the initial first index can be h, since the second index is at most h−1. The first time a zero column is encountered it follows an E_r. When both indices are at least N/3, the two-step decrease gives

    r ≤ |i−j|+1 ≤ h−N/3+1 < h−2.

Indeed each pair of positive transitions on the left spine subtracts one from each index, until one is one. From Fₖ with k>0 the left spine next takes K(k+1,k) with indices differing by one, so only small zero indices recur thereafter. In particular the extra excluded F_{h−2} when C=−1 cannot arise, since k≤c−1≤h−4.

The one possible high zero column is F_{h−1} itself. This requires h−1≤c+C≤b−1+Δ=h−1, so c=b−1 and C=Δ. As C+H≤Δ and H≥0 we have H=0. Expand every such literal occurrence once, including those off the chosen path. All its positive successors have weight at most h−1 and both indices at least h−1. Every zero-column successor is F_{h−2}, allowed here. The resulting equal tree has only low markers. Separation at level h proves the lower bound.

## 3. Finite comparison

Choose N as above and at least four larger than every input marker weight. Take M=N+Δ. Use the [same cut](2026-12-14-sole-route.md#which-equations-are-needed) as for the exposed records. Retain the positive markers through weight M except the exits E_s, N<s≤M, and retain Fₖ for k≤N+C. These finitely many definitions refer only to retained markers and exits. Both inputs lie inside.

For each b in the band N<b≤N+2·Δ, take a short jump as in section 2. **No tree along it is equal to E_c for a different c in the band.** If c<b, project the remaining suffix of this jump from E_c. It would reach a tree equal to a positive marker of weight b+Δ in cost at most T·N. If c>b, take the prefix to the supposed occurrence and project the short jump from E_c there. This would reach weight c+Δ up to equality from E_b at cost at most 2·T·N. Both contradict the lower bound. In particular the exits are pairwise inequivalent.

Starting at an exit E_b, follow its short jump and then descend from the positive marker of weight b+Δ to E_{b+Δ}. All head markers during this descent have an index at least b+Δ>M. On the left spine alone E_s passes to F_{s−1}, then K(s,s−1), so all first indices there are at most s. This excludes right branches from the count. For example V₃=(x (x y)) y places K(s+2,s) off the left spine. The [large index test](2026-12-14-sole-route.md#what-a-left-spine-reveals) separates all these nodes from every exit. Take the second short jump, still in the band, and repeat the descent. No exit is encountered up to equality on that second jump. From now on the E index u exceeds M+1. Every head in W(1,u) has first index at least u, and every head in any intermediate W(u+C+1,0) has first index at least u−1>M. Thus arbitrary further jumps followed by descents avoid the exits. The walk visits infinitely many different external markers.

On the first jump one issue remains. A proper node might equal the starting E_b itself. Take the **last** visited tree v equal to E_b, which exists by the exclusions just proved. From v the remaining walk meets no exit up to equality at any positive address length. This suffices even when v is not a root expansion of E_b.

**Transfer.** If v equals t by a finite proof and a walk from v reaches a marker z whose rule the proof omits, the same address reaches z from t. This is address preservation, not a claim that every reachable marker transfers. The two walks have equal nodes at each corresponding child choice by projection, since root openings preserve equality. Hence avoiding exits up to equality at positive address lengths transfers as well. For t=E_b this supplies routes to arbitrarily high external markers. Even a proof using all exit equations mentions only finitely many definitions, whereas the walk visits infinitely many distinct external markers.

Now if a tree t over retained markers and exits equals E_b, it equals v by a finite proof. Choose a later external marker z whose definition this proof omits. Following the same address from t to z forces a first exit. Before opening one, induction on the walk shows every node from t is still over retained markers and exits. Child choices preserve this, and the retained definitions satisfy this closure. Split the address just before that first exit opening. A root opening yields a constructor, so the first part of the address ends at the exit itself. At positive address length projection would contradict the property of the walk from v. At length zero t is a bare exit, necessarily E_b. This proves separation of each exit from all other trees over the retained set and exits.

The [restriction argument](2026-12-14-sole-route.md#a-rule-for-finite-congruence) now applies. Congruence on the two input values is decided using just the finite retained equations. This finishes the proof. ∎

The bounds are effective and large. There is no claim of practical efficiency. The proof is ordinary mathematics. [ManyExits.criterion](../formal/FrontierResearch/ManyExits.lean#L107) gives a separate Lean criterion for the last step on binary trees. To transfer the walk from v to the stated exits, use the finite proof v=E_b. For each sufficiently fresh external z on the walk, address preservation gives a matching path from E_b. At each chosen child the corresponding subtrees are equal, so the path has the same avoidance property. The construction of the paths, observations, bounds, product and algorithm are not formalized here.

The three subtree exclusions are confined to the tails. Removing them would require rechecking totality and every successor calculation. The [general one-letter problem](../research/questions/Q005.md) remains open.
