# Comparing different unary trees on different generators

13 December 2026 · [A054](../research/approaches/A054.md) · ordinary mathematical proof conditional on [shape recovery](2026-12-13-shape-recovery.md)

Use all binary proper atoms p = P_A given by

    p x y = (x x) A(y) x,

where A is any nonempty application tree on one placeholder. Call these trees shapes and use a shape T as an operation by substituting a word u simultaneously at all its leaves. Use ≡ for full βη conversion. The inputs are arbitrary finite application trees over the displayed atoms. The following questions are equivalent.

1. Is there a decision algorithm for all these inputs?
2. Is there one algorithm taking A and two trees over the **single** atom P_A and deciding their equality?

We prove the reduction from 1 to 2. The reverse uses a special case of the input grammar. An algorithm chosen separately for each A with no way to obtain it from A is not the hypothesis in 2.

Throughout, the bases u,v are closed inputs. Their outer shapes T,S may be arbitrary, even much larger than the bases. Only at the end will we set T and S to single leaves.

## 1. A numerical invariant

Recall the disjoint classes bare, partial and H. Here H consists of words with an application as left child. Let D(t) = t t. A call with head p is p p s followed by a finite list U of additional arguments. A head step replaces s by A(s) and prepends p to U. Every H word reaches such a call. The following comparison facts are from [the previous note](2026-12-13-shape-recovery.md).

* Bare atoms agree just when identical. Two partials agree exactly for identical heads and agreeing stored arguments.
* Two H prefixes with an argument each admit exact cancellation, comparing prefixes and final arguments separately. Application to a fixed operator also preserves and reflects equality, even for a partial operator.
* Two cores p p s and q q t agree exactly when p = q and s ≡ t. To compare arbitrary calls, advance the one with fewer extras until lengths agree, cancel from the end and compare the cores. Thus the two indices and all corresponding arguments, including the adjusted states, must agree.

Define a natural number r for each input.

* Set r(p) = 0 for an atom.
* Set r(p a) = 1 + r(a) for a partial.
* On H expose a call and use 1 plus the number of non-bare words in U. Do not count s.

This is well-defined and computable. One may stop at any exposed call since further head steps add only bare extras. Equal inputs have equal numbers. On H, align the lists as above, then corresponding entries agree and therefore are either both bare or both non-bare. On partials, descend to the stored word. For h in H it follows that r(h t) is r(h) plus one for non-bare t, and just r(h) for bare t.

**Growth.** For a non-bare generator u and any shape T we have r(T(u)) ≥ r(u). For h in H the sharper formula is r(T(h)) = r(h) + k, where k is the length of the left spine of T. Indeed write T(h) as h applied to k trees over h, each non-bare.

For a partial L = P_A a and nontrivial T, write T(L) = L X₁ … Xₖ with k ≥ 1 and Xᵢ trees over L. Then

    T(L) ≡ D(a) A(X₁) a X₂ … Xₖ.                                  (1)

For bare a this is a call with non-bare extra count k − 1, hence r(T(L)) = k ≥ 1 = r(L). Otherwise D(a) is in H and all the displayed arguments after D(a) are non-bare. Thus r(T(L)) = r(D(a)) + k + 1 ≥ r(a) + k + 1. Use induction on the proper stored subtree a for the last inequality, taking T = D there. This proves growth. In particular r(T(L)) ≥ r(L) + k − 1 for all k ≥ 1.

## 2. Trees on one non-bare generator are free

For any fixed non-bare u, T(u) ≡ S(u) holds exactly when T = S syntactically. For u in H, a leaf cannot agree with a fork by strict growth. Two forks split by cancellation, so induction suffices.

For u = L = P_A a a leaf and a fork belong to different classes. At two forks compare their left spine lengths. If both exceed one, both prefixes before the last argument are in H. Cancel and use induction on the two smaller pairs of shapes. If both equal one, cancel the common operator L and use induction on the right shapes. If just one equals one, expand it by (1) and cancel final arguments. This equates a with a tree over L, impossible since r(a) < r(L). The converse follows by reflexivity.

## 3. Intersecting sets of trees on two non-bare generators

**Lemma.** If u,v are non-bare and T(u) ≡ S(v), then either u ≡ Z(v) or v ≡ Z(u) for a shape Z. In the first case S = T∘Z, where composition replaces each leaf of T by Z. In the second case T = S∘Z. The shape assertions follow immediately from Section 2 and congruence. We prove the alternatives.

**Two H generators.** When both shapes have forks at their roots, cancel the final arguments and continue on the two right subshapes. At least one shape eventually becomes a leaf. This gives the required equation.

**H against a partial.** Let u = h in H and v = L = P_A a. We show h ≡ Z(L) by induction on the number of leaves of T, with S arbitrary. If T is a leaf we are done. S must have a fork, since T(h) belongs to H. If S has left depth at least two, cancel the final arguments and apply induction to the right shapes.

In the remaining case S(L) = L Y for a tree Y over L. Write T(h) = h X₁ … Xₖ, k ≥ 1. By (1) and cancellation we must have

    Xₖ ≡ a,       h X₁ … Xₖ₋₁ ≡ D(a) A(Y).

In particular a belongs to H and r(a) ≥ r(h). If k = 1 the second equation is impossible, since the right number is r(a) + 2. If k ≥ 2 the two last prefixes are in H, so cancellation gives Xₖ₋₁ ≡ A(Y). This is another equality between a smaller tree over h and a tree over L. Induction gives h ≡ Z(L), forcing r(h) ≥ r(L) > r(a), a contradiction. This rules out the remaining case.

**Two partials.** Let u = L = P_A a and v = M = P_B b. Orient the generators so r(L) ≤ r(M). We show that any intersection implies L ≡ M, by induction on the size of T with S arbitrary. Only two leaves can give a partial on each side. For two nontrivial shapes write the words as L X₁ … Xₖ and M Y₁ … Yₗ. If both lengths exceed one, cancel final arguments and use induction on the right subshapes.

If k = l = 1, expand and cancel. Then a ≡ b. Replace b by a throughout. Distinct indices are excluded by the [disjointness lemma for partials with a common stored word](2026-12-13-shape-recovery.md#3-disjoint-sets-of-trees-for-two-partials-with-the-same-stored-argument). Thus L ≡ M. If k = 1 and l > 1, the final comparison equates a with a tree over M, impossible since r(a) < r(M).

Suppose k > 1 and l = 1. The same argument gives

    Xₖ ≡ b,       L X₁ … Xₖ₋₁ ≡ D(b) B(Y₁).

Now b is non-bare and D(b) is in H. For k = 2 expand L X₁. Cancellation would give a ≡ B(Y₁), again impossible by r(a) < r(M). For k > 2 cancel to get Xₖ₋₁ ≡ B(Y₁). Induction applies to the strictly smaller left shape, independently of the size of B(Y₁). This finishes the proof of the lemma.

**Effective factor test.** Given T,S, checking S = T∘Z for some Z is a finite syntactic test. At the first leaf position of T take the corresponding subtree of S, if available, as the only candidate for Z. Rebuild and check all of S. Test the other order too. By the lemma, for non-bare u,v an equality of T(u),S(v) needs one of these factorizations and the corresponding equality involving Z. Each such equality suffices. This reduces to at most two comparisons with at least one bare **shape** (the identity operation), without introducing a new base word.

## 4. Comparing with a pure tree over one bare atom

Fix the bare atom p = P_B. Call any S(p) pure. Suppose T(u) ≡ S(p). We can compute a pure word W that must agree with the **whole** generator u, or reject, as follows. We will also test the resulting equality, so these are necessary steps only.

**For u in H**, proceed down the right branch of T. If T is a leaf return W = S(p) itself. Otherwise write T(u) = L(u) M(u), where L(u) is in H. The pure right side must be in H. Expose it to a call, and if necessary advance once so there is a final extra argument. Every step preserves purity. Cancellation implies that M(u) agrees with this pure final argument. Repeat on the smaller M.

**For u = P_A a**, first observe that equality of any tree over u with a pure word requires P_A = p. To prove this, take a finite proof of least height among all equalities between these two sets of trees, assuming there is an equality. A leaf on the u side suffices, since a pure partial can have only head p. Otherwise the u side is u X₁ … Xₖ with k ≥ 1. Both sides belong to H. A head step, a split or the choice of a child on the pure side never introduces an atom other than p.

Follow the proof to its first split. If k > 1, its right premise still compares a tree over u with a pure word, at strictly smaller height. The same is true if k = 1 and the u side has not stepped. In the remaining case it has stepped from u X₁ to D(a) A(X₁) a. Follow the left premise of the split to the prefix reached from D(a) A(X₁). If a is non-bare, D(a) remains in H, so the next split recovers A(X₁) against a pure word. If a is bare this prefix is a core with state A(X₁), possibly after further updates and with extra arguments. At splits take the left premise while any extras remain on this side. At zero extras take the right premise to compare the current state, still a tree over u, with a pure word. In both cases the selected split must occur. The side being followed remains in H, and the pure partner starts in H whenever a selected premise compares it with H. Between splits both stay in H. Finiteness rules out following steps forever. Thus again a shorter proof exists. We conclude that a least proof has the leaf on the u side, as claimed.

If T itself is a leaf return the candidate W = S(p). The direct check below will reject a different head. For a nontrivial T reject when P_A differs from p. Otherwise use (1). By repeatedly exposing the pure partner to a call with at least one extra argument and cancelling, remove Xₖ through X₂ from the left. This also works for k = 1 with no removals. The left side is now D(a) A(X₁) a with an H prefix before a. Expose the current pure partner, supplying an extra argument if necessary, and cancel once more. We have located a specific pure word z that must agree with the stored argument a. Return **W = p z**, since u = p a must agree with p z. All choices were effective and depended only on the two given words.

## 5. Descent and the decision procedure

For future recursive calls represent every argument by a shape and a base. Here is the bookkeeping for comparing u directly with S(v).

* The shape class of S(v) is immediate from the written tree. If both sides are bare, compare indices. Different classes reject. If both are partial, compare heads and then stored arguments. On the left this uses a strict subtree of u. On the right it uses either a strict subtree of v or a shape on v, since a new partial from applying a shape requires a bare v.
* For u in H, the exposure in Section 1 of the previous note uses only shapes on strict subtrees of u as states and extra arguments. Its head is a leaf of u. Indeed, exposing (x y) w keeps w under a shape, and the only duplication needing another exposure, when y = a b, uses (a b) y with a,b,y all strict subtrees of the original. No further argument is evaluated.
* For S(v) in H we can keep bases no larger than v. If v is bare every field is a pure tree over v. If v is in H use its exposed call and append the arguments given by S, each a shape on v. For v = P_B b with S nontrivial use (1). If b is bare, D(b) is the partial b b, so the state is B(X₁). Otherwise expose D(b) = (x y) b with b = x y. All bases of that exposure are subtrees of b. The appended arguments use only b or shapes on v. All cases choose a head present as a leaf of v.
* Check the two call indices. Align lengths as in Section 1. Advancing the shorter side just composes an outer shape with the state and inserts a copy of the head atom. Each inserted atom on the u side is a strict subtree, since u belongs to H. Compare the adjusted states and matching extras recursively.

Call this the **direct comparison**. Apart from an immediate answer, each child problem has new base sizes adding to strictly less than |u| + |v|, with tree nodes counted before putting on the shapes. For example, when the first base is in H, the state on that side has a strict subtree as its base. Each old extra also has a strict subtree as its base, and every new extra is an atom. On the other side each corresponding base has size at most |v|, even if S produces an arbitrarily large pure tree over a bare v. For partials only the stored comparison is passed on, with strict decrease on the left. Bare comparisons and mismatches have no children. The argument works in either order.

To decide T(u) ≡ S(v), use these rules, initially with identity shapes.

1. If both generators are bare, distinct ones give inequality. Indeed bare and partial results reveal their head, and any exposed call for a pure word has that same head. For the same bare generator ask the uniform single-atom procedure.
2. Otherwise if either shape is the identity, perform the direct comparison above.
3. For two non-bare generators, use the factor test of Section 3. For every possible factorization perform the corresponding direct comparison. Accept if any succeeds.
4. With exactly one bare generator, put it on the right. Use Section 4 to reject or find a pure W such that u ≡ W is necessary. Write W = V(p) and check u ≡ V(p) by direct comparison with bases u and p. Reject if it fails. If it holds, ask the single-atom procedure about T(W) ≡ S(p). In the partial case with a nontrivial T this is T(p z) ≡ S(p).

**Check on a partial.** For p = P_I with I the identity, let u = p p, T = D and S = D∘D. The two written words are identical. Extraction gives z = p and W = p p. The pure query compares (p p)(p p) with itself. Using z alone here would incorrectly compare a partial with an H word.

Each direct comparison terminates its local work before or between smaller recursive calls. It does not call these four rules on the unchanged bases. Section 4's own descent follows a strict right subshape or removes one of finitely many displayed arguments. Thus recursion on the sum of the sizes of the bases proves termination. Each step preserves both answers by the preceding lemmas and congruence. This proves the reduction.

**Example.** If h is in H, two different shapes on h always give unequal words by Section 2. In contrast, put p = P_A with A the identity. Then p p p ≡ p p p p. The freeness lemma cannot simply be applied to the remaining pure queries. The algorithm retains the single-atom hypothesis, and it does not decide the original TLCA problem.
