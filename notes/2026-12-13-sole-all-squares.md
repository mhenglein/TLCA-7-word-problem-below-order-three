# A simpler call rule allows squares on both sides

13 December 2026 · [A205](../research/approaches/A205.md) · ordinary proof · [reading](../reviews/all-squares.md)

**Theorem.** With C(I)=(x x) I and N(I,J)=(y C(I)) J, choose W rooted at N in the single grammar

    I ::= y | y y | N(I,I).

The two children of N are independent. Set P x y=(x x) B(x,y), B=y C(W). Full untyped βη conversion of arbitrary closed P-trees is uniformly decidable in this family.

Use the [right-square proof](2026-12-13-sole-mixed-leaf.md#setup) and its notation. In particular R=P P, S(t)=P t, D(t)=t t, T_I(a,b)=D(a) I(a,b) and F(h)=h (R W(P,h)). The new case is C(y y), anywhere in W. It can produce a generated state D(h). The prohibition on doubles in the earlier proof is false here. We replace the two uses of that prohibition and check the extra cases of each exclusion.

## A call with no predecessor

Suppose s is saturated of rank at least five and s≢F(w) for all w. **These two hypotheses suffice.** A direct proof R s≡R v gives a strictly cheaper direct proof Fⁱ(s)≡v, with i=r(v)−r(s)≥0. The converse holds by i root steps and congruence.

Repeat the [call proof](2026-12-13-sole-mixed-leaf.md#a-rule-for-one-call). The first split gives a cheaper proof Fⁱ(s)≡Fʲ(v). For j>0, i=0 is impossible. Otherwise compare F(h) and F(w) for the two preceding states, with h saturated of rank at least five. A bare w gives a partial. For w=S(c), matching ranks require r(w)=r(h), hence c≠P. Since h is saturated, the operator S(c) must fire. Its new last argument B(c,R W(P,w)) has rank **three**, while the unchanged last argument R W(P,h) has rank **two**. This is impossible regardless of whether h is a double. Consequently w is saturated too. [Costed cancellation](../formal/FrontierResearch/SoleProof.lean#L106) removes both advances while preserving the strict bound. Iteration gives j=0 and the rank determines i.

A useful consequence is that R s≢R v whenever r(v)<r(s). Only s needs the hypotheses for this consequence.

## The states at the new calls

Start with T_I(t,R) where p=r(t)≥3. Close the states under F, under h↦N(I,J)(P,h) and now also under h↦D(h). As before, a state is initial for the rule when its outer constructor is not F. All states have rank at least five, a saturated operator, and last rank at most their own rank.

We verify the hypothesis of the rule on every initial state. A saturated operator facing F(w) would see final rank 2 if w is saturated or 3 after firing a partial w. Bare w is impossible by class. A node at h and the new D(h) both have last rank at least five. In fact the same argument works for a node at **any** non-bare argument of rank at least four. Its operator is saturated, its rank is at least six and its last rank at least four.

For T_I(t,R) with I=y or a node, the [earlier argument](2026-12-13-sole-mixed-leaf.md#the-generated-states) works. In particular even when the right child is a square, the last rank inside the node is at most 3 against p+2. When I=y y the new state is D(t) D(R). Equality with F(w) would require w saturated of rank p+1, because the last rank is 2. Splitting requires

    R R ≡ R W(P,w).

The node W(P,w) has no predecessor by the preceding paragraph. The call rule with this node on the left contradicts r(R)=1. This proves the hypothesis on all initial states without circularity. For a call on an arbitrary constructed state first remove its outer F constructors by [restoration](../formal/FrontierResearch/SoleProof.lean#L48) as before.

## The operator can be a double

Consider h (R q) with h a generated state of rank n≥5 and q=I(P,h), including I=W in an F step. If its opponent has a partial operator S(z), matching ranks require r(z)=n−1. That opponent must fire, giving

    R q ≡ B(z,u).

The bare u gives rank n+2. Otherwise r(u)=1, so u=R and the required comparison is

    R q ≡ R T_W(z,R).

The state on the right has rank n+1 and has no predecessor by the preceding proof with t=z. Three cases exhaust q.

* If I=y, q=h has rank n. The call rule applied from the right excludes the comparison.
* If I is a node, q has rank n+2 and has no predecessor. Apply the rule from the left.
* If I=y y, q=D(h) has rank n+1. The call rule with zero advances forces D(h)≡T_W(z,R). Both operators are saturated. Splitting gives h≡W(z,R), of ranks n and 3, impossible.

Thus the literal split against a saturated operator is still forced. This replaces the second use of the no-double hypothesis.

For a node with operator h (R q), that operator itself cannot equal D(z). Its rank is n+1. For saturated z the split would compare R q of rank 2 with z of rank n. For partial z=S(c), the right side must fire and the comparison would be with B(c,z) of rank n+1. For D(h) the [previous argument](2026-12-13-sole-mixed-leaf.md#splitting-the-generated-states) uses only the bound on the last rank of h. Both arguments survive when h is a double.

At a starting state the new form D(t) D(R) against a partial operator S(z) would need D(R)≡B(z,u), with r(z)=p. Rank requires u=R, giving R R≡R T_W(z,R), impossible by the call rule. Split D(t) D(R) literally. The return D(R) is ordinary. Other starting states and nodes evaluated at (t,R) use the prior splits, now with the call rule available for every I.

## Squares under the other substitutions

The [three exclusions](2026-12-13-sole-mixed-leaf.md#returning-to-the-branching-argument) also involve a value I(a,b) at p=r(a)>0. For b=P the new value at a square is R. Otherwise b belongs to Eₚ, with p≥3, and the new value is D(b). Recall that each member e=S(t) v of Eₚ has rank p+2 and v is P, R or another member of Eₚ. It can fire to final rank 2 or p+3. In these exclusions I or H can now be the square itself. We check just the missing cases, retaining the earlier node calculations since their right child could already be a square.

**First exclusion.** The proof that e cannot equal D(z) is unchanged. Nor can e equal T_H(z,S(c)) for r(z)=r(c)=p when H=y y. Firing e gives last rank 2 or p+3 against p+2. This supplies the extra base case for the earlier induction on the final arguments of e.

For any u of rank p+2 we also have e≢T_W(z,u) for non-bare z. Indeed e must fire against its saturated operator and W(z,u) has rank p+4. Now compare e with T_{y y}(a,b).

* When b=P the latter has last rank 1.
* When b belongs to Eₚ the split would require B(t,v)≡D(b). For v=P the classes differ. For v=R the ranks are 2 and p+3. For v in Eₚ the saturated operators force b≡T_W(t,v), just excluded.

**Second exclusion.** Suppose I=y y and r(z)=p. We must exclude I(a,b)≡B(z,u). A bare b gives rank 1, impossible. For b in Eₚ we need D(b)≡B(z,u), hence r(u)=p+2. A saturated u would give b≡T_W(z,u), excluded above. If u=S(c), this partial operator must fire against the saturated b. The new last child B(c,T_W(z,u)) has rank p+3 against the final b of rank p+2.

**Third exclusion.** With T=T_{y y}(a,b), an opponent S(z) u of T would fire and violate the second exclusion. For D(T) it would force r(z)=p+1 and T≡B(z,u), so r(u)=p+1. As before, a partial u would fire, contradicting the second exclusion at rank p. For saturated u, a bare b=P leaves R of rank 1 against p+3. If b belongs to Eₚ then D(b) has rank p+3. The split at equal last ranks would require

    D(b) ≡ T_W(z,u).

This time both operators are saturated, giving b≡D(z), forbidden by the first exclusion. The cases of b T and (b T) J(a,b) now use the extended first exclusion. The split at D(b) itself does not involve I and is unchanged.

## Complete procedure and example

Use the [four comparison rules and finite closure](2026-12-13-sole-mixed-leaf.md#putting-the-rules-together) with these replacements. The new square at (a,P) returns R, at (t,R) returns D(R), and at (a,b) with b in Eₚ gives the earlier D(b) comparison. At (P,h) it gives the new state D(h). Its literal split compares h twice against smaller opponents. In the call rule only initial states need to have no predecessor. The finite stripping of leading F steps preserves cost, and the first split gives a strict drop. All recursive calls still face a strict subtree of the ordinary operand. All terminal pairs lie in the original finite set. The ordinary call proof retains its hypotheses because the squares have sort V and the outer left depth remains one. Thus the earlier soundness and induction on least certificate cost apply to every pair of closed inputs.

Take W=N(y y,y y), t=T_{y y}(R,P) and s=T_W(t,R). Here r(t)=3 and r(s)=5. The extra call produced by the right square again gives R s≡R F(s). Inside W(P,s) there is now the call R D(s). It satisfies

    R D(s) ≡ R F(D(s)),          R D(s) ≢ R s.

The first comparison takes a root step. In the second, D(s) is an initial state of rank 6 whose last rank is 5, so the no-predecessor rule applies against rank 5. The new procedure includes genuine doubles as states, with both signs of equality.

The grammar still excludes y (y y). At the bare substitution this tree becomes S(R), a partial distinct from R. It need not act as a call. The present theorem does not decide all B headed by y or the [one-letter question](../research/questions/Q005.md).
