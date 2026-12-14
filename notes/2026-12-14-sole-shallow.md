# The smallest height of a common reduct

14 December 2026 · [A223](../research/approaches/A223.md) · ordinary proof · [independent reading](../reviews/sole-shallow.md)

Fix a single binary letter

    P x y = (x x) B(x,y),           B = y V₁ … V_d,    d ≥ 1.

Applications associate to the left. Each Vᵢ is any application tree on x,y, even a single leaf. Work on arbitrary closed P-trees. Write S(a)=P a, D(a)=a a, R=P P and F(w)=B(P,w). A weak contraction replaces S(a) u by D(a) B(a,u) in any application context. Let h(P)=0 and h(f v)=1+max(h(f),h(v)). Define H(s,t) as the minimum height of a common weak reduct of s,t, or ∞ when none exists.

**Theorem.** The deterministic rules below give exact equations for H. Thus full untyped βη conversion holds exactly when their comparison tree is finite and has no failure. Every requested pair in a true comparison has **strictly smaller H**. In particular a repeated unordered pair along a branch certifies inequality. This holds at arbitrary positive left depth, including updates that identify a bare state with a non-bare one.

This gives a terminating test for any instance with finitely many reachable pairs. It also permits direct verification of a proposed height bound. It does not bound the graph on arbitrary inputs. Negative instances with infinite, nonrepeating branches remain an issue.

## The comparison

Use r(P)=0, r(f v)=1+r(f) if f is non-bare and 1+r(v) otherwise. The three shapes are bare P, partial S(a) and saturated k u with k non-bare. A saturated operator is itself of this last shape. For example R u is saturated but its operator R is partial. For a list of requested pairs the answer is one plus the maximum of their answers, with 1+∞=∞.

1. On identical inputs return their height. On unequal ranks or different shapes return ∞. Two partials S(a),S(c) request a,c.
2. At saturated rank two compare R u and R v. Find the first common value of the two rank sequences of Fⁱ(u) and Fʲ(v), starting at time zero. If none exists return ∞. Otherwise request the pair R,R and the pair of states at this first common rank.
3. Above saturated rank two, write the inputs as k u and l v. If both operators are saturated, or both are partial and r(u)=r(v), request k,l and u,v.
4. In the remaining cases fire every partial operator once, leaving any saturated operator alone. Thus replace S(a) u by D(a) B(a,u) where applicable. Request the two pairs of corresponding children of the resulting products.

The call calculation is finite. On a non-bare w, r(F(w))=r(w)+d. At P the first step reaches the positive rank r(F(P)). Each sequence therefore consists of an optional initial zero and one arithmetic progression of difference d. Compare the two initial zeros if present on both sides. Otherwise the positive progressions meet exactly when their first terms agree modulo d, and the first meeting is the larger first term. No search for a later matching rank is needed.

## Why heights work

By the ordinary result [C114](2026-12-14-sole-weak.md) conversion coincides here with weak convertibility. Separately, by [weak confluence](../formal/FrontierResearch/WeakOpen.lean#L169) this is equivalent to having a common weak reduct. Indeed, along a finite zigzag extend a common reduct by confluence at each forward edge, and prepend a reduction at each backward edge. All terms remain closed P-trees. The rank and three shapes are invariant. Contraction cannot lower height. At a redex the old height is max(h(a)+2,h(u)+1), and the new height is max(h(a)+2,h(B(a,u))+1), with h(B(a,u))≥h(u). The inequality persists under contexts. This proves the identical-input rule. At partial inputs only the stored word can reduce. The partial rule follows.

The critical operation is to project an actual common reduct onto a smaller one. Use the [left factor algorithm L](2026-12-13-sole-factors.md). For any natural m,

    L(f v,r(v)) = f,         t →* t'  implies  L(t,m) →* L(t',m).

The equality is literal. The second assertion keeps the direction of reduction. To see both, recall the algorithm. It returns P on bare or partial inputs and R on a saturated input of rank two. At higher saturated rank n+1 write t=k u. For saturated k take (A,W)=(k,u). For k=S(a) take (A,W)=(D(a),B(a,u)). Return A if r(W)=m and S(L(A,n−1)) otherwise. A has the height of k. Induction gives h(L(t,m))<h(t) for every application. For the literal assertion the only recursive case has k=S(a). Then r(B(a,u))>r(u), and L(D(a),r(a))=a by induction.

For a single step, induct on the larger endpoint height. At a root step of higher rank both computations have identical A,W. At an internal step the branch of the computation is unchanged. The smaller A makes zero or one step, except that a step inside a can be made in both copies of a in D(a). Intermediate doubles during the two copies have height at most the larger of the double heights, still strictly smaller than that bound on the original endpoints. Apply the induction hypothesis separately to each step and compose. The rank of W is preserved by congruence of the rank calculation. The constant base cases are unchanged. Composition now handles any path.

Consequently, if f v and g w with r(v)=r(w)=m reduce to Z, then f and g reduce to L(Z,m), of height strictly below h(Z). In particular we obtain two useful projections.

* A common reduct of D(a) and D(c) projects to one of a,c, since their ranks agree.
* If r(a)=r(c) and r(u)=r(v), a common reduct of B(a,u),B(c,v) projects to a common reduct of u,v. Apply L successively with the ranks of V_d,…,V₁ under substitution. On the two sides these numbers agree by induction on each Vᵢ. Literal recovery gives the shorter prefixes at every step. Their common reduct loses at least d in height.

These arguments work when the argument ranks agree, even at the bare state. They do not assert that equal updates always had arguments of equal ranks.

## Calls

Any reduct of R u is R Z with Fⁱ(u) →* Z for some i. Induct on the path, as the operator R cannot move. At a root contraction extend the assertion using preservation of reduction by F, making the same reductions in every copy of the argument. Thus a common reduct of the calls gives a common reduct Z of two states at matching ranks.

If a later meeting was used, both times exceed their first meeting times by the same number. Indeed from an equal rank onwards the two rank sequences agree term by term and increase strictly. Project the common state reduct past each extra F by the second projection above. At every such step the preceding ranks agree. The resulting common state reduct at the first meeting has height at most h(Z). Conversely, any common state reduct at that meeting gives a common call reduct by advancing both calls and reducing the states. The operator R has height one. This proves the exact maximum formula in rule 2, even when the first state reduct has height zero.

## Other saturated products

At S(a) u above rank two, a is non-bare. Until the root fires, all changes are inside a or u. Afterwards the operator is saturated and no further step at this root is possible. Whenever a path fires we can fire first. An earlier step inside a or u is then performed in every corresponding copy in D(a) and B(a,u). Hence the children of its final product are reducts of D(a) and B(a,u), respectively.

Two saturated operators never allow root steps, giving the literal maximum formula. With just one partial operator, it must fire to agree in shape with the saturated operator. With two partial operators, they fire together or neither fires on a path to a common reduct. If the last ranks differ, both must fire because internal reductions preserve rank. In all forced cases the children of any common reduct witness the requested comparisons, and any two such witnesses combine into a common reduct. This proves rule 4.

Finally suppose both operators are partial, S(a),S(c), with equal last ranks. Their stored words have equal rank. A common reduct reached without either firing gives the required two child witnesses directly. If both fire and reach Y Z, project Y from D(a),D(c) to a common reduct A of a,c. Then S(A) is a common reduct of the original operators of height at most h(Y). Project Z from B(a,u),B(c,v) to a common reduct of u,v of height at most h(Z). Their product is no higher than Y Z. Conversely two child witnesses always combine without firing. This proves rule 3 and completes the height equations.

Since every true request reduces the natural number H, finite branching gives a finite comparison tree on true inputs. Conversely induction on any finite tree without failure constructs the common reduct and proves its optimal height. If a branch revisits an unordered pair of finite H, strict decrease contradicts symmetry. One can thus reject a repetition as well as a failure. This argument needs no bound on unsuccessful derivations.

## Controls and scope

* With B=(y x) y, the state ranks from P are even and from R are odd. Thus R P and R R have no common reduct.
* With B=(y (x x)) (y y), put v=R R. The inputs S(R) P and S(R) v agree by the [bare collision](../research/approaches/A149.md). Their last ranks differ. Rule 4 compares v with itself and B(R,P) with B(R,v). The latter pair forces a step on its first side. Both can reach (v v) ((R (v v)) v), of height six. Splitting the resulting right children compares (R (v v)) v and v v, where the first operators are calls with states v v and R. The first common rank compares v v with F(R)=v v. The equations give six for the updates and seven for the inputs. A literal split of the inputs would have rejected.
* With B=y (y y) put t=R R. Comparing t and R t requests F(R)=R t against t. This is the original pair reversed, so the inputs differ. Here [C113](2026-12-13-sole-image.md) had a loop on an image question. The direct comparison proves the negative answer.

[A157](../research/approaches/A157.md) investigated a modified proof cost to make matched splits cheaper. Here the cost is an ordinary property of the closed trees. Rebuilding a candidate predecessor as in C113 changes the next pair. No decrease of H has been proved for that substitution. The result applies to the direct rules above. The [general problem](../research/questions/Q005.md) also permits bodies outside this family.
