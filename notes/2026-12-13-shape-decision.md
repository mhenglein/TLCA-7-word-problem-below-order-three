# Deciding arbitrary mixtures of unary updates

13 December 2026 · [A055](../research/approaches/A055.md) · ordinary mathematical proof

**Theorem.** There is one decision procedure for full βη equality of the lambda translations of all finite closed application trees over

    P_A x y = (x x) A(y) x

with A ranging independently over all nonempty binary trees of applications on one placeholder. The algorithm also decides weak convertibility, which coincides with that equality **in this family**.

A shape T is such a tree. T(u) substitutes u at all leaves. The identity shape I has one leaf. D(u) = u u. Write ≡ for βη equality. A weak step contracts a saturated atom anywhere in the tree. Weak convertibility is the reflexive, symmetric, transitive closure of these steps, equivalently of head steps in arbitrary application contexts. We allow different atoms even when they behave the same on particular arguments. For instance, for p = P_I and q = P_D,

    p q (p p) → (q q) (p p) q ← q q p.

The decision below compares their first arguments q, q and their transformed second arguments I(p p), D(p). Both tests succeed. In contrast, p q p and q q p have unequal images I(p), D(p), a bare atom and a partial. Both terms have infinite head computations.

The main difficulty is that the updated states A(t) can grow indefinitely. We limit the pairs that have to be remembered. Then a second argument shows that a cycle among them really does mean failure.

## 1. Facts used from the earlier proofs

Use [recovery](2026-12-13-shape-recovery.md) and [Sections 1 to 3 of the factor argument](2026-12-13-shape-reduction.md). We do **not** assume a procedure for the single-atom case.

Write an input word as p a₁ … aₖ, parenthesized to the left. Its depth is k. Depths zero, one and at least two define the disjoint classes bare, partial and H modulo ≡. Bare heads agree only when identical. Equal partials have identical heads and agreeing stored arguments. Head steps on H keep it in H. In particular both sides of h b ≡ k d, with h,k in H, can be split, recovering h ≡ k and b ≡ d. Every common shape cancels, meaning T(u) ≡ T(v) implies u ≡ v.

For non-bare u,v, equality T(u) ≡ S(v) requires one of

    S = T∘Z and u ≡ Z(v),       T = S∘Z and Z(u) ≡ v.             (1)

Here composition substitutes the second shape at every leaf of the first. Each condition suffices. The syntactic test for a factor Z is effective. It is a subtree at a leaf position of the outer factor. Both orders can succeed syntactically only for T = S and Z = I, giving the same comparison.

Recall the computable invariant r. It is zero on bare atoms and r(p a) = 1 + r(a). On H reach a call p p s followed by a list of extras, and count one plus the number of non-bare extras. The state s does not count. Such a call always exists by the exposure proof. Its next step adds a bare extra, so this number is stable. Equal words have the same r. Write d(Z) for the depth of a shape, counting left edges down to its first leaf. For non-bare v we have

    r(Z(v)) ≥ r(v) + d(Z) − 1.                                     (2)

For v in H this holds even without the subtraction. No bound on the right branches follows for arbitrary Z.

## 2. Comparing two written words

We first give rules on actual words, before implementing the finite bound. We will need more than preservation of equality. Give the [four-rule system](../research/claims/C019.md) the extra axiom p = p for each bare atom, at height zero. Other leaves also have height zero. Each inference has height one plus the maximum of its premise heights. The axiom is sound and the old rules are complete, so finite proofs still characterize ≡. All comparisons are symmetric by exchanging the sides of a proof.

**Splitting.** In a proof comparing two H words, follow initial head steps until the first split. This must occur, since neither side can be opened with a fresh variable or be a leaf of a proof. When both words have depth at least three, the last arguments are unchanged through those steps. The right premise compares them. Restore all the initial moves on the prefixes above the left premise, dropping the last arguments. This gives a proof for the original prefixes. Both resulting proofs have strictly smaller height than the incoming proof. This observation still works when the last arguments contain a fresh variable.

**A boundary at depth two.** A word p a b has partial prefix p a. Before any step this is not in H. After one step we have

    (D(a) A(b)) a,       p = P_A,

with prefix in H, and this property persists. The same holds with a fresh variable as b. Thus at the first split of two depth-two words either neither side has moved or both have. A split with just one moved would compare a closed partial with an H prefix. For a fresh last argument the H prefix may be open. Substituting any closed word for the fresh variable gives the same impossible comparison of classes.

**Partials.** From a proof comparing p a and p c recover one for a and c of strictly smaller height. A split does so immediately. Otherwise the proof probes both sides with a fresh z. Follow the two depth-two words to their first split. With neither moved, use induction on the shorter proof for p a and p c in the left premise. With both moved, the right premise compares a and c. This exhausts the rules.

**Common shapes without a height increase.** If T(u) and T(v) have a proof of height n, then u and v have one of height at most n. By [C045](../research/claims/C045.md) the generators agree. A mixed bare and non-bare pair is therefore impossible. If either is bare, both are the very same atom, so use the bare axiom. Otherwise use induction on T. The leaf is immediate. For a fork whose two instantiated words have depth at least three, split and apply induction to the right subshape. The only remaining case has both generators partial, u = p a and v = p c with identical head by recovery, and d(T) = 1. At the first split, if neither side has moved, the left premise suffices. Otherwise both have moved and the right premise proves a ≡ c. Split with the zero-height axiom p = p to obtain a proof for u and v. This costs at most the original height.

**Rules for H.** The following list gives conjunctions of necessary comparisons. Each has a proof of strictly smaller height whenever the parent has a proof.

* With both depths at least three, split off the last arguments as above.
* With just one depth two, say p a b against h t with h in H, use

      a ≡ t,       D(a) A(b) ≡ h.                                  (3)

  The first side must move before the first split, since otherwise the prefixes have different classes. From that split recover both comparisons by restoring all prefix moves except the required first move of p a b. The split and this move have been saved.
* With both depths two, compare p a b and q c e, with p = P_A, q = P_B. Require

      a ≡ c,       b ≡ e        if p = q,
      a ≡ c,       A(b) ≡ B(e)  if p ≠ q.                          (4)

  If neither side moved before the first split, the partial comparison requires p = q. Use its stored arguments and the right premise. If both sides moved, we have a shorter proof comparing a and c and a shorter proof comparing D(a) A(b) and D(c) B(e), restoring any prefix moves after the first on each side.

  For non-bare a,c, D(a) and D(c) are in H. Split to get the comparison of A(b) and B(e). Otherwise a and c are the same bare atom w = P_C. The prefixes in question are w w A(b) and w w B(e). In their proof, count extra arguments after the state on each side. At a head step the count increases by one, the state is transformed by C and the new extra is w. At a split with two positive counts follow the left premise, decreasing both by one. A split with just one zero count is impossible by the classes. The finite proof must reach a split with both counts zero. The numbers of head steps there are equal, since both began at zero and removed the same number of extras. Thus the right premise compares

      Cⁿ(A(b))   and   Cⁿ(B(e))

  for the same n. Remove the common shape Cⁿ without a height increase. In both cases we now have a shorter proof comparing A(b) and B(e). If p = q then A = B, so this compares A(b) with A(e). Remove the common A without a height increase. This proves all required strict height bounds.

Every rule suffices in the opposite direction by congruence and the displayed head step, including (4) by stepping both sides. These sufficiency arguments need only weak convertibility. The same applies to rebuilding a partial from a common head and matching stored arguments, and to restoring a common shape in (1).

## 3. A finite set of comparisons

Let F be the finite set of atoms in the two initial inputs, and let U be their updates. Both initial words and every later word use only F. Make the following two sets.

* The **bases** are all subtrees, including the whole trees, of the inputs and of A(q) for every A in U and q in F.
* The **shapes** allowed in representations are finite compositions of subshapes of members of U, including the empty composition I. This set can be infinite. It is closed under subshapes. In a composition L∘M a subtree is either inside a copy of M or is N∘M for a subtree N of L. Induct on the number of factors.

Use representations T(u) with a base u and an allowed shape T. If u is bare, require T = I. These representations are closed under taking actual subtrees by the same subtree argument and closure of bases. They also support putting an update A around any represented word. Compose for a non-bare base. On bare q use the new base A(q) with identity shape. This last rule is why we included A(q) even if absent from the two inputs.

**Prepare a pair.** Initially both shapes are I. If a represented word is bare, answer immediately by the classes and bare comparison. Otherwise both bases are non-bare. Use (1), rejecting if neither syntactic factor exists. Orient the result as

    u ≡ Z(v).

Resolve a tie by retaining the given order. This replacement is just common shape removal on the written words, so a true pair still has a proof of no greater height. Reject if (2) would fail, that is, if

    d(Z) > r(u) − r(v) + 1.

Remember only these prepared pairs (u,Z,v). Their set is finite and effectively bounded. The path to the leftmost leaf of T∘S follows that of T and then that of S. Thus d(T∘S) = d(T) + d(S). Each factor other than I has a fork at its root, hence positive depth. Delete all copies of I. Only finitely many possible factors remain, all drawn from subshapes of the input updates. Thus we need at most 1 + max r(u) factors, with the maximum over the finite bases. The argument bounds the number of factors even for shapes with long right branches.

**Process a prepared pair.** Write each actual word by its head and the list of its arguments along the left spine. Every argument has a representation as above, since each is a subtree. For different classes reject. For partials check heads and send the two stored arguments for preparation. For H use the rules in Section 2 as follows.

1. At two long lists (both lengths at least three), send the final arguments for preparation and continue locally on the shortened lists.
2. In (3), send a,t for preparation. Continue locally on the shorter prefix of the deep side and the list for D(a) A(b). This new list consists of the spine arguments of a followed by a itself and A(b), with head the head of a. The representation invariant therefore holds. The prefix as a whole need not have a representation.
3. At two lists of length two send the two pairs in (4) for preparation and finish local work. Every required argument is representable.

The local loop terminates **before** relying on any answers to its emitted comparisons. Order the two lists together by the sum of the tree sizes of their first arguments, then the sum of the list lengths. At step 1 the first sum stays fixed and the second decreases. At step 2 with a non-bare, its new first argument is a proper subtree of a, and the other first argument stays fixed. For a bare, its new first argument is a itself and the new list still has length two. The other list loses one. This gives strict lexicographic descent in all cases.

## 4. Decision and scope

Generate the reachable graph from the initial preparation. Expand each prepared pair just once, adding edges to its emitted prepared comparisons and marking any local rejection. Immediate successes need no edge. There are finitely many vertices and each expansion is effective and finite.

Return no if there is a reachable rejection or a directed cycle. Otherwise return yes. For necessity, a true vertex has no local rejection. Each emitted child has a strictly shorter proof, by at least one rule of Section 2 and then preparation without an increase. In particular the *least* possible proof height strictly decreases along every edge from a true vertex. No true vertex can reach a rejection or a cycle. This does not require finding any proof height.

For sufficiency, use reverse topological order in the finite graph with no rejection or cycle. The local rules read backwards reconstruct weak convertibility from the children, even when the local computation made several splits before stopping. Preparation reads backwards by congruence, so the original pair is weakly convertible. Weak steps translate to β steps. This proves the theorem for full βη and the asserted coincidence.

The proof uses arbitrary shapes, without an oracle, even on just one atom. It depends on the rightmost copy of x, which records a at the first step of p a b, and on the special form of the update. The [original problem](../research/problem.md) requires all proper bodies of both orders. The coincidence with weak conversion already fails there for the two η-equivalent atoms described in the problem statement. This ordinary argument extends neither the formal input type nor the kernel replay for [C044](../research/claims/C044.md).
