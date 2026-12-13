# Only the first two arguments need to be leaves

13 December 2026 · [A173](../research/approaches/A173.md) · ordinary argument

**Theorem.** Choose finitely many non-erasing binary letters P x y = B(x,y). Require each B to be η-normal and have left depth at least two. Define left depth by d(x)=d(y)=0 and d(L U)=d(L)+1. In **every** subtree L U of B require

    d(L) < 2   implies   U is a leaf.

A uniform algorithm decides full untyped βη equality of all closed application trees over these letters together. Here η-normal means B is not M(x) y with y absent from M. There are no inner binders, so this is exactly the root test. Both bodies and inputs may be arbitrarily large.

For example, P x y = x x x (y y) passes. More generally we may put any tree of the prescribed syntax in the third argument, provided the whole body passes the variable and η tests. In x x x (y y), y occurs only inside the last argument. This case is intentional.

## The comparison rules

Apply [C019](../research/claims/C019.md). We keep the finite procedure of [A171](2026-12-13-sole-left-comb.md) with a new finite set. For clarity, the facts about the letters needed by its proof are as follows.

* Every head step preserves free variables because both arguments occur. Induction on a finite four-rule proof gives equal sets of free variables. A root step on P a b gives an unready application since d(B)≥2. Thus an unready operator stays unready and any step on its application is internal to that operator.
* A bare letter cannot equal any non-bare word. For a variable z a partial P z cannot equal any unready word. To see this take a least-cost failure of either assertion, charging a split or a fresh test one on a branch and head steps zero. A bare side forces a fresh test, which would give a cheaper failure of the second assertion. For P z, a direct split forces a cheaper failure of the first assertion. A fresh test against an unready word U gives P z w against U w. The right operator stays unready and lacks w. At the first split, a left side that did not step gives a cheaper failure of the second assertion. If it did step the left side is B(z,w), built from variables alone. Its final argument must be exactly w to match w. Indeed a tree of variables has no β or η step and normal forms are unique. But in this case the operator contains w by η-normality. That contradicts the free variable test. This also explains why a compound final argument made of w alone causes no difficulty.
* Bare letters are βη-normal, so their equality requires identical bodies. Abstracting z and applying η gives the same conclusion from P z ≡ Q z. We identify letters with their bodies.

## The finite set

Take A to be all subtrees of the two closed inputs and one variable z. Form V from A and **all subtrees** of every B(a,b) for input letters and a,b in A. Use the finite set

    U = V ∪ {w z | w ∈ V is closed}.

U contains both inputs and is closed under taking children. Only additions of the form w z are made in the second part, so every closed member of U already belongs to V.

**Key fact.** Every P a in U has a in A. Every P a b in U has both a,b in A. These are literal statements, before reduction.

Inside A the assertions follow by taking subtrees. In a substituted body, a node is either inside an inserted argument or comes from a literal node L T. In the latter case the substituted operator has left depth at least d(L). If the node is P a or P a b, this operator has depth zero or one. Thus T was a leaf. Its value, the final argument, belongs to A. In P a b, the child P a also belongs to V by subtree closure. If this child falls inside an inserted word, a belongs to A by subtree closure of the input. Otherwise the same literal-node argument applied to P a gives a in A. Finally a node added by the second part has last argument z and operator in V. This proves the fact.

## Decision and proof

On the finite square of U start with identical pairs. Repeatedly add a pair when one of the following conditions holds, in either orientation.

1. Both words are applications, and both corresponding child pairs are present.
2. One entire word is exactly P a b with no trailing argument, and the pair obtained by replacing it with B(a,b) is present.
3. Both words are closed, at least one is a partial, and their applications to z form a pair already present.

The key fact and the definition of U keep all premises inside the square. The process stops. Soundness follows respectively from congruence, β and the fresh-variable rule.

For completeness take a four-rule proof and induct on its cost. On either side keep the exact root steps before the first split, variable match or test. Once a head step is internal to an operator, it stays there until that rule because the operator remains unready. For instance a head step on P a b c is internal to its operator P a b. Omit these internal steps for the moment. A variable match is identical. At a split restore the steps in the operator premise. Both premises now compare children in U at strictly smaller cost. At a test restore the omitted steps inside the applications to the fresh variable. Readiness and free variables have not changed. A bare side forces identity. An open ready side must be P z by the key fact, and forces identity as well. In every remaining test the pair is closed with a partial side. Rename the fresh variable to z. The premise before any internal steps belongs to the square and has smaller proof cost. Induction supplies the required premises. Finally restore the retained exact root steps by condition 2. This proves completeness. In particular the procedure does not require a uniform size bound on internal reductions.

## What breaks at the early positions

Write R=P P and b=P R, and use R b as both inputs when computing A. Then b b is absent from A.

* If the first position can carry a compound, P x y = x (y y) y allows R b → P (b b) b. The stored input b b falls outside A. [C017](../research/claims/C017.md) decides this example by another method.
* At the second position P x y = x x (y y) gives R b → R (b b), and iteration keeps doubling the last argument. [C087](../research/claims/C087.md) decides this letter by a different proof.

These are failures of the key fact for the proposed set. Neither implies undecidability. The new test applies to its stated mixed alphabet and hence also to a single such letter. It is an ordinary proof, separate from the Lean development.
