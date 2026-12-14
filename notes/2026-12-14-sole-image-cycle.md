# A finite set of ground equations follows every required comparison

14 December 2026 · [A219](../research/approaches/A219.md) · ordinary proof · [independent reading](../reviews/sole-image-cycle.md)

Fix any nonempty application tree G(x,y). Use finite closed trees on one letter

    P x y=(x x) B(x,y),        B(a,w)=w G(a,w).

Write S(a)=P a, D(a)=a a, R=P P and F(w)=B(P,w). Take the deterministic reductions of [C113](2026-12-13-sole-image.md), including the reverse reduction from an image question M(a,t) to equality of t and B(a,p(a,t)). Continue expanding all questions, even if the expansion is infinite.

**Theorem.** If the original equality or image question is true for full untyped βη conversion, one finite list of ground equations suffices for every equality and every image question reached. Each generated M(a,t) has a witness in this same congruence. Moreover each of the two inputs of every generated M is congruent to a subterm of a listed equation. The number of different pairs of classes of generated inputs is at most the number of equations on the list.

Here a ground equation is a single concrete instance

    S(c) v = D(c) B(c,v)

with c,v fixed closed words. It can be used in either direction inside any context. The list permits no substitution in c or v. We exclude an initial image question from the count unless it too is generated. A single arbitrarily long path needs no enlargement of the list.

In particular, **all subterm ranks throughout a true expansion are bounded**. Exhibiting necessary questions of unbounded rank, even just at internal subterms, refutes the initial question. There is no assumed bound on the heights of weak reducts or on the time to reach those questions.

## A factor calculation inside the smaller congruence

Let T be any list of ground equations as above. Use ~ for exactly the congruence it generates. Since ~ is contained in full conversion, it preserves the three classes bare P, partial S(a) and saturated h u with h non-bare. It preserves rank, given by r(P)=0 and r(f v)=1+r(f) for non-bare f, 1+r(v) otherwise. Only P and R have ranks zero and one respectively. The rank of G(a,v) depends only on the two input ranks.

The [left factor](2026-12-13-sole-factors.md) satisfies a stronger property, for **every** m.

    t ~ t'      implies      L(t,m) ~ L(t',m).
    L(f v,r(v)) = f         literally.

Recall that the default at a bare or partial input is P, and at a saturated input of rank two the result is R. At higher saturated rank n+1 write t=k u. Form H,W as k,u for k saturated and D(a),B(a,u) for k=S(a). In this second case a is non-bare. Return H when r(W)=m and S(L(H,n−1)) otherwise. The recursion decreases height. The literal equation follows by induction on height. In the partial-operator branch r(B(a,u))>r(u), and L(D(a),r(a))=a by induction.

For preservation, consider one listed step in a context, in either direction, and induct on the maximum endpoint height. The base outputs depend only on class and rank. At a higher-rank root step the two calculations give literally the same H,W. At an internal step both evaluations use the same branch, since k keeps its class. If k=S(a), the step within k must be inside a. In all cases H ~ H' and W ~ W' by congruence. For the recursive comparison of H,H' we need a path below the original maximum height. With a step inside a, perform that same step in each copy of a in D(a), one after the other. Every intermediate double with possibly different copies has height at most the larger of the two double heights. In the other cases there is at most one step in H. Thus induction and transitivity apply. This proves preservation along any finite path.

It follows that D(a) ~ D(c) implies a ~ c by using equal ranks and the literal equation. As in C113 take p(a,t)=P for a bare or partial t. For saturated t use L(t,m), where m is the rank of G at input ranks r(a),r(t)−1. Then

    p(a,B(a,u)) = u,        a ~ c and t ~ v imply p(a,t) ~ p(c,v).

These are literal recovery and congruence preservation. In particular, B(a,·) induces an injection on ~ classes, even though the ground equations may enable only a few steps.

## Which changes of presentation are available?

View a product by the pair of ~ classes of its two children. Internal steps leave this pair unchanged. Root changes are precisely the edges supplied by T, with endpoints taken modulo ~. Any such edge can be used from any representative of its starting pair by congruence. Thus two products are ~ related precisely when there is a finite path between their pairs. This argument is about paths of presentations. It does not assume that a product is determined by its two factors in the reverse direction.

* The bare word has no edge. For a partial word the operator is bare and there is no root edge. Equality of two partials in this congruence therefore reduces to equality of the stored inputs.
* For saturated words above rank two each edge connects a partial-operator presentation S(c) v to a saturated-operator presentation D(c) B(c,v). At either end the other endpoint is unique as a pair of classes. In the forward direction use cancellation of S, immediate because a partial has no root step. In reverse use cancellation of D followed by recovery with p. Hence every component is a singleton or a single undirected edge, disregarding duplicates.
* At saturated rank two the only operator is R. The state classes have a subset of the arrows [v] → [F(v)]. There is at most one successor and at most one predecessor, by recovery. Rank grows strictly on each arrow, including at P. Every simple path is monotone, since a turn would require two distinct predecessors or two distinct successors. States of equal rank in a component therefore have the same class.

These statements hold for every T. In particular one cannot invoke an arbitrary instance of the defining rule merely because its terms have the right shapes.

## Propagating a finite proof

Start with a true equality. By [C114](2026-12-14-sole-weak.md) take a finite weak conversion and list exactly the ground instances used. For a true initial image question first use its equivalent equality from C113. Freeze this list T.

Take any equality valid in ~. The three component descriptions justify the comparisons of children in C113 whenever the two presentations have the same type above rank two, or have equal state ranks at a call. In a mixed comparison S(a) u ~ h t with h saturated there must be a listed edge with

    a ~ c,       u ~ v,       h ~ D(c),       t ~ B(c,v).

It gives the three required conclusions D(a) ~ h, u ~ p(a,t), and t ~ B(a,p(a,t)). The last is the equality used to expand the generated image question M(a,t). Its input pair is in the classes of c and B(c,v) from that edge.

For R u ~ R t with r(u)<r(t), take the final edge of the simple ascending path. It is listed with c=P, and t ~ F(v). Thus p(P,t) ~ v, the call with state p(P,t) remains in the component, and t ~ F(p(P,t)). Again the new image inputs are in the classes of c and B(c,v). Reverse the roles for descending ranks. The argument does not rely on hitting every integer rank.

This proves propagation along every finite prefix by induction. Every generated image comparison uses the same list, down to its supplied witness. The displayed association with one edge proves the count of classes.

For the subterm assertion, take the finite set U of subterms of the initial equality and of all listed sides, including P and R. If z is ~ related to a member of U, every subterm of z is ~ related to some member of U. Follow a finite path from that member. At each replacement, newly inserted subterms are on a listed side, surrounding subterms are congruent to their former values, and the rest are unchanged. This proves the assertion by induction. It applies to both sides of every generated image equality by the edge just found. Between image questions the C113 traversal uses subterms, D(a) and recovered candidates. The double belongs to the class of the operator on the saturated side. Each candidate belongs to the class of the v of its edge. A newly written call on a candidate belongs to the preceding call class. The subterm assertion therefore continues to hold. Take the maximum of the ranks in U.

## What the bound does and does not detect

For G=y y put t=R R. The question M(P,t) calls itself, as in C113. It is false. Its repeated rank alone gives no contradiction. Also, finite ground congruences need not have finite classes. With G=(x x) y one allowed equation

    R P = R (P (R P))

already produces representatives of unbounded height by replacement at the inner R P. All their subterm ranks are bounded. This checks the distinction between the two bounds independently of the expansion algorithm.

The bound depends on a finite proof of a true answer. We have no input-only bound and no proof here that a true expansion cannot revisit an identical question. The remaining task is to exploit or exclude such repetition, including paths that remain within finitely many classes but have no syntactically repeated pair. This leaves the general [one-letter problem](../research/questions/Q005.md) open.
