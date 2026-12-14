# A generated call whose other input cannot advance

13 December 2026 · [A202](../research/approaches/A202.md) · ordinary proof · [reading](../reviews/mixed-leaf.md)

**Theorem.** Let C(H)=(x x) H, N(I,J)=(y C(I)) J and choose a tree W rooted at N in the grammar

    I ::= y | N(I,J)          J ::= I | y y.

Set P x y=(x x) B(x,y), B=y C(W). One algorithm decides full untyped βη conversion of arbitrary closed P-trees. In particular y y may occur at any number of right children. It cannot be the argument of C.

The [earlier branching argument](2026-12-13-sole-nested-bare.md) descends on the literal opposing tree. The new square introduces a call, and two calls need not agree on their literal children. We show that at these new calls a match can be chosen with **zero** advances on the opposing side. This restores descent even if many steps are needed on the generated side.

## Setup

Use P bare, S(t)=P t partial, and h u saturated when h≠P. Put R=P P, D(t)=t t,

    T_I(a,b)=D(a) I(a,b),      B(a,b)=b T_W(a,b),      F(s)=B(P,s)=s (R W(P,s)).

Write ≡ for full βη equality. Use the [rank and first-split facts](2026-12-13-sole-nested-bare.md#facts-about-a-first-split). In particular r(P)=0, r(S(t))=1+r(t), r(h u)=1+r(h) for h≠P. Classes and ranks are invariant. At rank above two a partial operator S(t) can fire once leaving D(t) and B(t,u). A saturated operator only moves internally. On a mixed pair the partial must fire, and on two partials either both fire or both stay. Restoring paths in the operator premises costs nothing. All resulting child proofs have strictly smaller cost, counting splits and fresh tests along a branch.

For p=r(a)>0 we have r(T_I(a,b))=p+2, B(a,P) partial of rank p+3, and B(a,b) saturated of rank r(b)+1 for b≠P. For any non-bare b the value of a node N(I,J) has rank r(b)+2. Its last argument has rank r(b), r(b)+1 or r(b)+2. These formulas hold also for the node when its first input is P.

## A rule for one call

Here is the part that does not require the whole branching argument. Suppose a closed saturated s has rank at least five and satisfies

1. s≢F(w) for every w.
2. No Fⁱ(s), including s, is equal to a double.

Then a direct proof of R s ≡ R v gives a strictly cheaper direct proof of

    Fⁱ(s) ≡ v,       i=r(v)−r(s) ≥ 0.

Conversely this last equality suffices by i root steps and congruence.

Indeed the [first split of calls](../formal/FrontierResearch/SoleProof.lean#L62) and [description of their paths](../formal/FrontierResearch/SoleProof.lean#L96) give a cheaper direct comparison Fⁱ(s)≡Fʲ(v). If j>0 and i=0 this contradicts 1. If i,j>0 write the pair as F(h),F(w). Here h is saturated. A bare w gives a partial F(P), impossible. For w=S(c) we have r(w)=r(h)≥5, so c is non-bare. The operator w must fire against h, forcing h≡D(c), contrary to 2. Thus w is saturated. The [costed cancellation](../formal/FrontierResearch/SoleProof.lean#L106) strips the two advances while keeping the strict bound. Repeat until j=0. Ranks along the left orbit increase by one at every step. This proves the rule including rejection when r(v)<r(s).

## The generated states

Take a parameter t of rank p≥3, and form the following finite expressions inductively. The collections as a whole can be infinite.

* A starting state is s=T_I(t,R) for any I in the grammar.
* Close the states under h↦F(h) and h↦N(I,J)(P,h). Call a state **initial** for the comparison rule if its outer constructor is a starting state or a node, so no outer F is present.

All states are saturated of rank at least five. Every state has a saturated operator and final rank at most its own rank. We check two more facts.

**No state equals a double.** For a starting state the last argument I(t,R) has rank 1 or 3, while a double of rank p+2 has final rank p+1 or p+2 at the split. The latter alternative is the fired form of a partial z in D(z). Next take any state h of rank n. The word h (R q) has rank n+1 and last rank 2, so it cannot be a double. This includes F(h). A node is

    (h (R I(P,h))) J(P,h).

Its rank is n+2. Against D(z) with z partial, firing would make h (R I(P,h)) equal to a double, already excluded. With z saturated both its children would have to equal z. The only J(P,h) of rank n+1 is D(h). Again this is impossible. The last-rank assertion above follows at once from the displayed shapes.

**No initial state equals F(w).** A bare w gives a partial. With w saturated, F(w) has last rank 2. With w partial, matching the saturated operator on the left forces firing and last rank 3, since R W(P,w) has rank 2. Ranks of the whole words ensure that w cannot have rank one. For an initial state formed by a node its last rank is at least five. For a starting state T_I(t,R), only I=N(H,J) against a partial w=S(c) could remain. Here r(c)=p. Write G=R W(P,w). This split requires

    (R T_H(t,R)) J(t,R) ≡ B(c,G) = G T_W(c,G).

Both operators are saturated. The left final rank is at most 3, and the right one is p+2≥5. This proves the second fact.

We can now compare R s for **any** state of this construction. First strip all outer F constructors on s. The step R h → R F(h) justifies each removal in both directions, with [restoration](../formal/FrontierResearch/SoleProof.lean#L48) from a proof on R F(h) to one on R h at the same cost. Apply the preceding rule to the remaining initial state and the opposing call R v. No other saturated shape has rank two. Any requested comparison now faces the strict subtree v.

In particular **R s ≢ D(R)** for every generated state s, since D(R)=R R has opposing state of rank one. This consequence also holds when s has outer F constructors.

## Splitting the generated states

We need comparisons with arbitrary ordinary opponents. In any of the following cases reject a rank or class mismatch first. At an application with a saturated operator, to justify splitting into literal children it suffices to rule out an opponent S(z) u. Such an opponent would have to fire and supply D(z) as operator and B(z,u) as last child.

* For h (R q) with h a generated state, h cannot be a double. For (h (R q)) J(P,h) its operator cannot be a double either. Split both forms literally. The q that occurs here is I(P,h) for I=y or a node, and hence a generated state. Compare R q by the call rule.
* D(h) occurs at a right square. With n=r(h), a partial opponent operator would force r(z)=n−1 and h≡B(z,u). If u=P the whole B(z,u) has rank n+2, which excludes that case. If u≠P we have r(u)=n−1. Its final rank at the split is n+1 for a saturated u and n+2 for a partial u that fires. The saturated operator of h keeps its last rank at most n. This rules out that opponent. Split D(h) literally.
* A starting state T_I(t,R) against S(z) u would require r(z)=p and I(t,R)≡B(z,u). The leaf has rank 1, impossible. The node has rank 3, so r(u)=2. The possible final ranks on the right are p+2 or p+3, both above 3. The left operator is saturated with last rank at most 3. Split T_I(t,R) literally into D(t) and I(t,R).
* In a node I(t,R)=(R T_H(t,R)) J(t,R), a partial opposing operator would force r(z)=1, that is z=R. But R T_H(t,R)≢D(R) by the call rule. Split this node literally. This returns calls on starting states, further nodes, R or D(R).

Only D(t) in this list needs to return to the earlier construction. Below, t will always be a T built at a bare substitution. All right squares with second input R give the small ordinary D(R).

## Returning to the branching argument

We check the changes to the [three exclusions](2026-12-13-sole-nested-bare.md#three-exclusions). For p≥3 let Eₚ be the least set of words S(t) v with r(t)=p and v equal to P, R or another member of Eₚ. These have rank p+2. If they stay, the final ranks can be 0, 1 or p+2. If they fire, the possibilities are 2 for v=R, and p+3 otherwise. Take the following pairs (a,b), writing p=r(a).

* If b=P allow p≥1. Each I(a,P) is P or a member of Eₚ₊₂ by induction. The new J=y y gives R in the final position of a node.
* If b belongs to Eₚ require p≥3. Then I(a,b) has rank p+2 or p+4, while J(a,b) can also have rank p+3 at the square.

When b=R use the generated states above. In the next checks T denotes T_I(a,b) for either of the two listed pair types. The index I always excludes a square at its root.

**First exclusion.** No e in Eₚ for p≥3 can equal D(z), since the latter's possible final ranks are p+1 or p+2. With a saturated z compare 2 or p+3 against p+1. With a partial z compare 0, 1 or p+2 against p+1 if both stay, and 2 or p+3 against p+2 if both fire. Nor can e equal T for the same p. The latter's last rank belongs to {0,p+2,p+4}, whereas e would have to fire.

We still have e≢T_H(z,S(c)) for r(c)=r(z)=p≥3. Here are the details of the induction on the length of the last-argument chain of e=S(t) v.

* Firing gives B(t,v)≡H(z,S(c)), with the right rank p+1 or p+3. The new possibility v=R gives left rank 2, impossible. Otherwise the left rank is p+3 so H=N(L,J). Since the right side is saturated, v is in Eₚ. Splitting the two saturated operators gives v≡S(c) T_L(z,S(c)).
* Write v=S(d) w. The right final rank is p+2. With w=P or R, staying is impossible. Firing both gives either a partial against a saturated word or rank 2 against p+3. Thus w belongs to Eₚ. [Equal-rank cancellation](../formal/FrontierResearch/SoleCancel.lean#L340) gives w≡T_L(z,S(c)), contradicting induction. The cancellation is only used for this contradiction.

**Second exclusion.** For r(z)=p and either type of pair, I(a,b)≢B(z,u).

At the leaf with b=P this follows by rank. With b in Eₚ one needs r(u)=p+1. If u is saturated b must fire to final rank 2 or p+3 against p+2. If u=S(c), the comparison b≡S(c) T_W(z,S(c)) is excluded by the second bullet of the previous proof, using the first exclusion.

At a node one needs r(u)=p+3. The right final ranks are p+2 or p+3. With b=P the left is in Eₚ₊₂, giving 0, 1, p+4, 2 or p+5. These sets are disjoint even at p=1. With b in Eₚ the left operator is saturated. A last leaf b matching T_W(z,u) must fire, giving final rank 2 or p+3 against p+5 because W is a node. A last node has rank p+4, impossible. A last square D(b) of rank p+3 could match only after u=S(c) fires, with r(c)=p+2. This would require D(b)≡B(c,T_W(z,u)). Both operators are saturated, and the last ranks p+2 and p+4 disagree.

**Third exclusion.** Each of the following admits only a literal split against a saturated operator.

* For T, a partial opposing operator S(z) forces r(z)=p and I(a,b)≡B(z,u), excluded above. For D(T) the same assumption forces r(z)=p+1 and T≡B(z,u), so r(u)=p+1. A saturated u would leave last rank p+3, outside {0,p+2,p+4}. A partial u=S(c) fires with r(c)=p, forcing I(a,b)≡B(c,T_W(z,u)), again impossible.
* For b T with b in Eₚ, the operator b is not a double. For (b T) J(a,b), its operator cannot equal D(z). A saturated z would force b≡T, and a partial z would force b equal to a double. Both contradict the first exclusion.
* For D(b) with b in Eₚ a partial opposing operator forces r(z)=p+1 and b≡B(z,u), hence r(u)=p+1. With u=S(c) the final ranks differ both before firing (0, 1 or p+2 against p+3) and after firing (2 or p+3 against p+4). If u is saturated, write b=S(t) v. Its step forces B(t,v)≡T_W(z,u). A bare v gives a partial and v=R gives rank 2. For v in Eₚ both operators are saturated, forcing v≡D(z), impossible.

This verifies every new child in the two listed pair types, including a square at a non-bare substitution.

## Putting the rules together

Use the [ordinary finite set and ordinary calls](2026-12-13-sole-subterm.md#a-finite-comparison). The first test there is automatic at outer depth one. Both I and J translate to sort V, including y y. Here is why the extra squares need no marking argument away from a non-call with bare last input. At a call the bare substitution F(P) has height b, the expanded body height. All of its parts are small, even where D(P) is partial. At a non-bare substitution by u the square becomes D(u), a saturated word. At its join, a site is possible only for u=P z. Then the stored input z has height below M and the final argument u is partial of height at most M. If z=P the site is a call on this same small u. This applies to any expanded non-call with non-bare last argument and to an advance requested at a non-bare state of a call. Elsewhere in the substituted tree the same [closure proof](2026-12-13-sole-subterm.md#why-the-domain-suffices) applies. At a non-call, any new site inside a copy of D(a₀) requires a₀ partial and has small data. If the final input u is saturated there is no further site. If u is partial, both u and the stored input have height at most M, so the remaining new data have height at most M+b. At a call, states inserted at C keep the rank and height bounds there, since the square has left depth one. In particular, within an argument of larger depth a square still introduces no bare ending. No marking at these steps is used.

Only the children requested from firing S(a₀) P with a₀ non-bare remain. Replace just that case as in the [previous comparison](2026-12-13-sole-nested-bare.md#closing-the-finite-comparison). Its first child D(a₀) is ordinary since h(a₀)≤M. If both sides fire and end in P, only the comparison of their doubles is needed, by diagonal cancellation. If both fire and just one ends in P reject the class mismatch. If only this side fires, additionally compare B(a₀,P) against the literal opposing last argument by the special rules below.

Keep the generated side symbolic, including the history of each parameter. Halt at P, R, D(R) or D(a₀) by returning the ordinary comparison against the current opponent. All four are in the finite set. Reject rank and class mismatches before proceeding. The entry is S(T_W(a₀,P)).

1. Compare a generated partial S(T) against S(z) by asking for T against z. The [partial comparison](../formal/FrontierResearch/SoleProof.lean#L212) yields a cheaper certificate. A double certificate gives a cheaper direct proof by [paired splitting](../formal/FrontierResearch/SoleCancel.lean#L44) because T is saturated of rank at least three.
2. At the forms in the third exclusion, compare literal children with a saturated operator on the other side. A pair (a,b) is created initially as (a₀,P) or by the next rule. Thus D(a) is either the seed double or a D(T). For a leaf use the parameter itself. A non-bare b in Eₚ retains its construction as a node evaluated with second input P.
3. At such a node S(t) v, t=T_I(a,P) has rank k≥3 and v is P, R or a previously constructed member of Eₖ. Write the opponent as h u.
   * If h=S(z), compare t,z and v,u. In the case where both stay, the split and rule 1 give cheaper proofs. When both fire, use the first split on D(t),D(z) and B(t,v),B(z,u) as in [rule 4](2026-12-13-sole-nested-bare.md#the-special-comparison). Paired splitting on the doubles gives a cheaper proof on t,z. If v=P then u=P by class. If v=R then u=R by rank one for u. In either case it is the requested original pair v,u that is identical. The fired pair B(t,v),B(z,u) need not be literally identical. The cheaper proof of t≡z and v=u imply B(t,v)≡B(z,u) by congruence. Soundness needs no cost bound on that reconstructed proof and can also use congruence on the original site. The algorithm asks for no fired pair in this branch. Otherwise v is saturated and r(v)=r(u)=k+2. The last ranks of the two B values also agree at k+2. Paired splitting on these values therefore yields a cheaper direct proof on v,u. The test on the original children is sufficient by congruence.
   * With saturated h, the generated side must fire. Compare D(t),h and B(t,v),u. The case v=P gives a new S(T). A member v of Eₖ gives v T_W(t,v). Both use the pair (t,v). The extra case v=R gives **R T_W(t,R)**, a call on a starting state with parameter t.
4. For this last call and all calls it generates use the call rule and [state splits](#splitting-the-generated-states) above. The starting parameter is always a T from a bare substitution. Thus D(t) goes to rule 2. Calls inside a node at a state h take arguments I(P,h), again states. A right square gives D(h). The only extra forms at a starting state are those from I(t,R), covered by the fourth state split.

At a generated call strip the finitely many outer F constructors before making a recursive comparison. Record them as part of the construction, without any search for equivalents. A positive advance on the generated side is bounded by the rank of the literal opposing state. Every recursive comparison, including one returned by the call rule, uses a strict subtree of the opponent. The terminal ordinary requests need no further size bound on the generated calculation. Each has already passed through the strict cost drop at entry. Thus the comparison computes a finite list of ordinary premises, or rejects, with no circular appeal to their truth.

Close the [ordinary rules](2026-12-13-sole-square-call.md#finite-comparison) on the finite square. Every requested comparison suffices by congruence, the specified root steps and diagonal cancellation where used. For completeness induct on the least cost of a direct proof or a proof on doubles. The ordinary rules preserve their earlier argument, including the strictly cheaper certificate on the stored inputs of partials. At the new special entry, induction on the opponent as above gives only cheaper ordinary premises. This proves the full decision without a normalization assumption.

## A positive and negative comparison

Take W=N(N(y,y),y y), a₀=R, t=T_{N(y,y)}(a₀,P) and s=T_W(t,R). The new branch is visible in

    B(a₀,P) = S(D(a₀) (S(t) R))
            → S(D(a₀) (D(t) (R s)))
            → S(D(a₀) (D(t) (R F(s)))).

Here r(t)=3 and r(s)=5. A literal split of R s and R F(s) fails on ranks 5 and 6. The call rule takes one advance on s and succeeds. Replacing F(s) in the final display by R preserves the whole rank but now asks for R s≡D(R), excluded by the call rule. The previous splits are forced by the three exclusions and the saturated opponent D(t), so there is no other successful comparison.

If y y is permitted as the **left** child I of N, then I(P,h)=D(h). That state is a double by construction. The proof that F(h) can always be split literally uses the absence of doubles in the states serving as operators. The [extension](2026-12-13-sole-all-squares.md) replaces the ban on doubles by a comparison of final ranks. The [one-letter question](../research/questions/Q005.md) remains open.
