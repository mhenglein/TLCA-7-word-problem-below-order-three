# Compare a branching family by descent on the other word

13 December 2026 · [A200](../research/approaches/A200.md) · ordinary proof · [reading](../reviews/nested-bare.md)

**Theorem.** Let C(U)=(x x) U. Choose a finite non-leaf W by the grammar

    U ::= y | N(U,U),          N(U,V) = (y C(U)) V.

The two children can be chosen independently. Fix P x y=(x x) B(x,y) with B=y C(W). There is a uniform decision procedure for full untyped βη conversion of arbitrary closed P-trees.

The difficulty is a comparison starting at (P a) P. Its expansion can create a new site with a taller stored argument, which can itself contain many such sites. The algorithm never needs to put any of those new sites into its finite set. When one side starts generating them, it follows literal subtrees on the other side. The reason is a restriction on which generated words can be the result of an expansion.

## Facts about a first split

Use S(t)=P t, D(t)=t t, R=P P and the [rank](2026-12-13-sole-square-call.md#the-clock) r(P)=0, r(h u)=1+r(h) if h≠P, r(P u)=1+r(u). The classes are bare P, partial S(t), and saturated h u with h≠P. The body B starts at y at left depth one. Hence rank and [class](../formal/FrontierResearch/SoleGraph.lean#L91) are invariant. All words here are closed over P. We use the [four-rule characterization](../research/claims/C019.md) with proof cost the maximum number of splits and fresh tests on a branch. These facts concern full conversion even when neither side normalizes.

In any direct proof comparing saturated words of rank above two, their [first split](../formal/FrontierResearch/SoleProof.lean#L62) has the following [two possibilities on each side](../formal/FrontierResearch/SoleCancel.lean#L24), with [head paths restored](../formal/FrontierResearch/SoleProof.lean#L58).

* A saturated operator stays on its side of the split. Only steps internal to it are possible.
* A partial operator S(t) with t≠P can stay, or fire once at the root of S(t) v, leaving operator D(t) and last argument B(t,v). The new operator is saturated.
* The two operators at the split must have the same class. Thus a single partial operator must fire. Two partial operators must either both stay or both fire. The equalities on the two resulting pairs of children have strictly cheaper direct proofs, including any restoration.

A certificate for an ordinary comparison is a direct proof or one on the doubles. Both imply equality by [diagonal cancellation](../formal/FrontierResearch/SoleCancel.lean#L87). Two partials with non-bare stored inputs give a strictly cheaper certificate on those inputs by [partial comparison](../formal/FrontierResearch/SoleProof.lean#L212). If one input is saturated, a double certificate on them gives a cheaper direct proof by the [paired split](../formal/FrontierResearch/SoleCancel.lean#L44). Their ranks agree and exceed one, and the alternative there needs two partials. This observation will keep the special comparisons on direct proofs only.

## Ranks of the constructed words

Write T_U(a,b)=D(a) U(a,b), so B(a,b)=b T_W(a,b). When r(a)=p>0, every T_U(a,b) has rank p+2. For b non-bare, B(a,b) has rank r(b)+1. For b=P it is partial of rank p+3.

For each p≥1 let Eₚ consist of finite words

    S(t) v,       r(t)=p,       v=P or v in Eₚ.

Use the least such set, so repeatedly taking v ends at P. Every member is saturated of rank p+2. Its possible final ranks at the first split are 0 or p+2 if it stays, and p+3 if it fires.

In the rest of the proof a pair (a,b) is admissible when r(a)=p>0 and b is either P or a member of Eₚ. The following holds for every such pair.

* At a leaf U=y the value U(a,b) is b, of rank 0 or p+2.
* At U=N(H,V) the value is (b T_H(a,b)) V(a,b), of rank p+4. For b=P it belongs to Eₚ₊₂ by induction on V. For b in Eₚ its operator b T_H(a,b) is saturated and its last rank is p+2 or p+4.

Thus U(a,b) always has rank in {0,p+2,p+4}. Membership in Eₚ controls the final ranks at a split even when the stored inputs are different.

## Three exclusions

**1.** A member e of Eₚ is never equal to a double D(z). Indeed r(z)=p+1 would be necessary. With z saturated, e must fire and gives final rank p+3 against p+1. With z partial, both sides staying gives 0 or p+2 against p+1. Both firing gives p+3 against p+2. Also e cannot equal T_U(a,b) for an admissible pair of first rank p. It must fire, and p+3 is outside the three possible ranks of U(a,b).

We need another exclusion with a *different* second input. For any c,z of rank p and any H in the grammar,

    e in Eₚ   implies   e ≢ T_H(z,S(c)).

Prove this by induction on the number of successive last arguments from e down to P, for all H at once. Write e=S(t) v. It must fire, giving

    B(t,v) ≡ H(z,S(c)).

For H=y the ranks are p+3 and p+1. Otherwise H=N(I,J), and the right side has saturated operator S(c) T_I(z,S(c)). If v=P then B(t,v) is partial, impossible. Otherwise v is in Eₚ. Both operators are saturated, so the split forces

    v ≡ S(c) T_I(z,S(c)).

Write v=S(d) w. If w=P, neither staying nor firing on both sides is possible. Staying compares P with a saturated word, and firing compares the partial B(d,P) with the saturated B(c,T_I(z,S(c))). If w belongs to Eₚ, the two final ranks agree at p+2. Apply [SoleCancel.cancellation](../formal/FrontierResearch/SoleCancel.lean#L340), equivalently [SoleCancel.split_iff](../formal/FrontierResearch/SoleCancel.lean#L247), to (S(d) w, S(c) T_I(z,S(c))). Its second conjunct gives w≡T_I(z,S(c)). This contradicts induction since w is two last arguments down from e. This exclusion and the next one need only the equality. Neither theorem here asserts a strict cost decrease.

**2.** For an admissible pair (a,b) of first rank p and any z of rank p,

    U(a,b) ≢ B(z,u)      for every u.

At a leaf with b=P this follows by rank. With b in Eₚ the right side must have rank p+2, so r(u)=p+1. If u is saturated, b must fire and the final ranks p+3 and p+2 differ. If u=S(c), compare b=S(t) v with S(c) T_W(z,S(c)). As in the preceding paragraph, v=P is impossible. Otherwise the same second conjunct of SoleCancel.cancellation at final rank p+2 gives v≡T_W(z,S(c)), excluded by 1.

At a node the required rank is p+4, so r(u)=p+3. The possible final ranks on the right are p+2 if it stays and p+3 if it fires. When b=P the left belongs to Eₚ₊₂, giving only 0, p+4 or p+5. When b belongs to Eₚ, the left has saturated operator and final rank p+2 or p+4. The only possible match has rank p+2. It requires V=y in U=N(H,V), so

    b ≡ T_W(z,u).

Here b must fire, giving final rank p+3, whereas the last child W(z,u) has rank p+5 since W is a node and r(u)=p+3. This is the point where we use that W is not the leaf.

**3.** For the following generated words, an equal opponent cannot have a partial operator. In the list T=T_U(a,b) with an admissible pair, and any use of b as operator assumes b in Eₚ.

* T itself. Against S(z) u the rank forces r(z)=p. The opponent must fire and then U(a,b)≡B(z,u), contrary to 2.
* D(T). Against S(z) u the rank forces r(z)=p+1. The opponent must fire and then T≡B(z,u). This requires r(u)=p+1. A saturated u would leave final rank p+3 against 0, p+2 or p+4. In this new comparison of T with B(z,u), a partial u=S(c) must fire, with r(c)=p. This would force U(a,b)≡B(c,T_W(z,u)), again excluded by 2.
* b T. Firing the opponent would give b≡D(z), excluded by 1.
* (b T) V(a,b). Firing would require b T≡D(z). With z saturated this forces b≡z≡T, excluded by 1. With z=S(c) it forces b≡D(c), also excluded by 1. Here r(z)=p+2, so c is non-bare.

Ranks above two ensure that none of these opponent tests encounters a call R u. These exclusions apply to equality proofs, irrespective of the number of reductions before a first split.

## The special comparison

Start with a non-bare ordinary input a₀ at the site S(a₀) P. Compare B(a₀,P)=S(T_W(a₀,P)) with an ordinary word. Keep the construction of the left side explicit. Initially the pair of parameters is (a₀,P). In a pair (a,P) a node N(H,V) denotes

    S(T_H(a,P)) V(a,P).

Firing this site introduces the pair (T_H(a,P),V(a,P)). It is admissible by the rank calculation, including when V=y. For a pair (a,b) with b≠P, b is exactly an earlier such node evaluated with second input P. Retain that representation. Thus every stored a other than the seed is a constructed T. All non-bare second inputs here are represented by nodes with a known stored T. In the following rules use literal shapes and ranks, without asking whether the constructed word has a smaller equivalent representative.

Reject a class or rank mismatch first. Compare the following forms against the current opposing word.

1. For P test identity. For D(a₀) return the pair with its opponent as an ordinary request.
2. For S(T) demand an opponent S(z) and compare T with z. Partial comparison gives a cheaper certificate, which yields a direct proof at smaller cost since T is saturated.
3. For any of the four forms in exclusion 3 require a saturated operator on the other side and compare the two pairs of literal children. All have cheaper direct proofs by splitting. A T gives D(a) and U(a,b), a D(T) gives T twice, and a node (b T) V gives b T and V. A b T gives b and T. A leaf value U(a,b) denotes b.
4. For a node S(T) v made at a bare substitution, write k=r(T). Here v is P or a member of Eₖ. Its opponent has form h u.
   * If h=S(z), require T≡z and v≡u. With neither side firing, partial comparison and the split give the cheaper direct proofs. If both fire, the split gives D(T)≡D(z) and B(T,v)≡B(z,u). The first gives a cheaper direct proof on T,z. In the second, v=P exactly when u=P by class. When both are bare, check identity. Otherwise the two operators v,u have equal rank k+2. The final arguments T_W(T,v),T_W(z,u) have equal rank k+2 as well. Apply [SoleCancel.paired](../formal/FrontierResearch/SoleCancel.lean#L44) to the proof on B(T,v),B(z,u) at its own index m. Both operators have rank greater than one. The alternative with two partial operators is impossible since v is saturated. The first alternative gives a direct proof v≡u of index strictly below m. We use the same theorem on D(T),D(z) with the saturated operator T and equal final ranks k. Thus the rule costs less even in the fired case.
   * If h is saturated, fire the generated side. Compare D(T) with h and B(T,v) with u. Both proofs are cheaper. For v=P the new last word is S(T_W(T,P)). Otherwise it is v T_W(T,v), a case of rule 3 with the new admissible parameters.

The leaves and parameters are interpreted immediately by their retained construction. In particular returning to an earlier node entails no search for its history. Each recursive comparison takes a strict subtree on the opponent side, even when the generated side has grown. The rules therefore terminate. Conversely every choice gives an equality by congruence and the displayed root step when used. At the terminal return of D(a₀) the proof cost need not drop. At every recursive call the cost drops strictly. Since the entry is always S(T_W(a₀,P)), each returned pair has passed through rule 2. Its strict drop uses [SoleProof.partials](../formal/FrontierResearch/SoleProof.lean#L212) and, for a certificate on doubles, [SoleCancel.paired](../formal/FrontierResearch/SoleCancel.lean#L44). Thus, starting with a direct proof at entry, induction on the opponent gives true ordinary requests of strictly smaller certificate cost. No upper bound on the size or the rank of the generated words is needed.

## Closing the finite comparison

Use the [finite set and call rule](2026-12-13-sole-subterm.md#a-finite-comparison) for nested calls. Every subtree of the unexpanded N-tree of W translates to sort V there. Each inserted C(H) has sort G, including C(W), and B has outer depth one. The first depth test is automatic. The call argument uses only that test, including when a bare state advances. In the latter case the entire result is the small B(P,P). The [proof for non-bare last inputs](2026-12-13-sole-subterm.md#why-the-domain-suffices) uses no marking. Thus we need only replace the rule when a non-call S(a₀) P fires. Its first child D(a₀) is ordinary, since the bound h(a₀)≤M applies there. The only possible new site in it has a₀=S(c) with data c,a₀ of heights at most M.

* When both sides fire and both end in P, ask only for equality of their doubles D(a₀),D(z). This is a cheaper operator comparison, and diagonal cancellation suffices for soundness.
* When both sides fire and only one ends in P, the final children cannot match by class.
* When just this side fires, the ordinary operator comparison remains. The final comparison is precisely the special one against the other final argument. It has a cheaper direct proof by the first split. If needed reverse the proof without changing cost.

During the special calculation, D(T) and B(T,v) are symbolic expressions outside the list of ordinary requests. They need no membership test in the finite set. At entry the opponent is the literal last argument of the other ordinary word. Rule 2 takes its stored child, rule 3 takes its two children, and rule 4 takes either the stored child and the last argument or the two children. Thus every opponent passed to a terminal rule is a strict subtree of the original ordinary word. The only new ordinary premise at such a return is D(a₀) paired with that subtree. The two members belong to the finite set by the bound on a₀ above and by subtree closure, respectively. Iterate the [ordinary rules on pairs](2026-12-13-sole-square-call.md#finite-comparison) from identical pairs, with these replacements. Special comparisons compute finite lists of ordinary premises or reject. They never need to know the truth of their premises while generating the lists. Soundness follows from the rules just proved. For completeness use the same induction on least certificate cost as for the ordinary rules. In particular for distinct words a proof on doubles supplies a cheaper direct proof on the pair or a cheaper double proof on the stored inputs of two partials. No equality test on a new unbounded ordinary domain was assumed.

## An example with two branches

Take U=N(y,y), W=N(U,U) and a₀=R. Put t=T_U(a₀,P) and v=S(T_y(a₀,P)) P. Then

    B(a₀,P) = S(D(a₀) (S(t) v))
            ≡ S(D(a₀) (D(t) (v T_W(t,v)))).

The stored input t already contains v. After firing, v is also the new second parameter. Rule 4 takes the saturated-operator branch on the displayed right side. Replacing the last occurrence of v T_W(t,v) there by P preserves the rank of the whole opponent but makes equality impossible. Rule 4 would require a saturated word equal to P. This example exercises the non-bare branch that is absent when every right child in W is y.

The argument only covers this grammar. Allowing a leaf to be replaced by y y can make the bare substitution partial, outside Eₚ and the bare case. Nor does the proof address other shapes of P. The [general question](../research/questions/Q005.md) stays open.
