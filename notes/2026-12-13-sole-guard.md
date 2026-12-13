# Only a bare ending needs the smaller bound

13 December 2026 · [A155](../research/approaches/A155.md) · ordinary argument for a syntactic class

Fix P x y = (x x) B(x,y), where B is an application with leftmost leaf y. Words are arbitrary finite closed trees over P and equality is full βη conversion. In B impose these tests on **all** subtrees.

1. Every application whose leftmost leaf is x uses only x.
2. The subtree y x is absent.
3. In a subtree (y L) y, the tree L uses only y.

These conditions work for B = (y (x x))(y y), even though the update at the stored input P P identifies two states of different ranks. They do not ask that the update be injective.

Write S(a)=P a and t(a)=P a P. Use the rank r, edge height h, comparison clauses and proof cost of the [working paper](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/200cee47331e9cee14e6a052d25677b4d2ec52fc/paper/sole.tex). Take M to be the maximum of h(B) and the two input heights. Set K=2M. Require, at every subtree w of each requested word,

* h(w) ≤ K(r(w)+1),
* h(w) ≤ K if w is a partial S(a),
* h(a) ≤ M if w=t(a).

Only the last bound is new. It permits a tall partial to appear as the operator of an application, provided that the argument is non-bare.

## Proof of closure

The inputs satisfy the bounds. Subtrees inherit them. A double D(s)=s s on a non-bare input has a saturated root with a non-bare last argument. Both rank and height rise by one. D(P) has height one. Thus doubling preserves every bound.

Consider a request for B(a,u) after a step on P a u. The partial P a is already a subtree, so h(a)<K. The same reasoning applies to every call iteration, with a=P. In that case P a u is R u with R=P P. In a later iteration only the previous state u is known to satisfy the bounds. This suffices because a=P by definition, h(a)=0 and R is small.

First suppose a,u are both non-bare. Every new application at a node of B is saturated since its operator is non-bare. Its last argument is also non-bare. Thus neither special bound has a new instance. At a y-headed node of positive left depth the rank is at least r(u)+1. Height is at most max(h(a),h(u))+M ≤ K(r(u)+2). Any x-headed application is pure in x by test 1. Its height is therefore at most h(a)+M ≤ 2K and its rank is at least one.

If a=P and u is non-bare, every x-only substituted subtree is small, of height at most M. A new application rooted at a y-headed node remains saturated and has the same rank and height bounds just proved. The only possible new t(b) requires a last argument P. Thus its syntactic right child is x. Its left child would have to become a partial. An x-only tree stays small. An application headed by y is saturated, and the leaf y is excluded here by test 2. This proves the small bound whenever it is needed.

Finally suppose u=P. Then h(a)≤M by the third bound on the source t(a), also valid when a=P. The whole substituted tree has height at most M+h(B)≤K. This proves the first two bounds everywhere. It remains to check t(b) at each new application. If a=P the entire result has height h(B)≤M. Otherwise, the right child producing P can only be the leaf y. For the left child to give S(b), it must either be the leaf x, in which case b is inside a, or a fork y L. In the latter case test 3 forces L to contain only y, hence h(b)≤M. This exhausts the cases. A substituted application cannot be the bare letter.

## Conclusion and boundary

The initial proposal in issue 267 restricted only subtrees x L with an immediate leaf operator. That test missed higher applications headed by x and was insufficient for the height estimate above. Test 1 corrects it. For example (x x) y has an x-only bottom fork but can contain u of arbitrarily large height without its rank increasing with r(u).

The preceding proof verifies the required conditions for the same procedure. The search stores only pairs below the height limit K(K+2) after splitting a higher rank. Rejection of a repeated vertex on a path is complete by strictly cheaper premises, using the general diagonal result on the soundness side. This gives an ordinary decision procedure under the three tests. It does not prove termination of arbitrary rewriting. In particular, for B=(y (x x))(y y) the bare-ending step can add height, but no new t(b) with a large b can be created.
