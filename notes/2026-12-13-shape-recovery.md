# Recovering inputs under arbitrary unary trees

13 December 2026 · [A053](../research/approaches/A053.md) · ordinary argument for a larger restricted alphabet

Let a shape be any nonempty application tree over one placeholder. Write A(y) for its value when all leaves are replaced by y. Take the binary proper atoms

    P_A x y = (x x) A(y) x

for **all** shapes A, mixed freely as leaves of closed application trees. Call these trees words. Write ≡ for full βη conversion of the lambda translations. Let D(y) = y y.

**Claim.** For every shape T and words u,v,

    T(u) ≡ T(v)   iff   u ≡ v.

In particular every core R_A u, with R_A = P_A P_A, remembers its whole state up to conversion. Neither conclusion presupposes termination of the head steps. The diagonal powers of [C043](../research/claims/C043.md) are a special case. Here A might instead be (y y) y, or y (y y).

The obstacle with a bare stored argument was isolated in [issue 128](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/128). Comparing the diagonals of L = P_A q and M = P_B q for q = P_C leads to comparing Cⁿ(A(L)) with Cⁿ(B(M)). Neither shape size nor term size is known to decrease. We track **proof height** while allowing the shapes on the two sides to be different.

## 1. Cancellation and the three classes

A word is a bare atom, a partial P_A a, or a word with an application as left child. Call the latter class H. All words in H are unready for the fresh probe and stay in H under every head step. This is immediate from the body and preservation of extra arguments. Thus

    h a ≡ k b   iff   h ≡ k and a ≡ b,       h,k in H.            (1)

By [C019](../research/claims/C019.md) there is a finite comparison proof of an equality. Both sides can take head steps only on their prefixes until a split, and a split must occur. Its right premise compares the unchanged last entries. Its left premise compares the reached prefixes, giving the original prefix equality by reversing the head steps. The converse is congruence. This works on open arguments too when the specified prefixes remain unready throughout their head steps.

Call R_A s followed by any additional list U a call with state s. Its one head step replaces s by A(s) and prepends P_A to U. Every H word reaches a call by head steps. Indeed for (x y) w, if x is an application expose x y and append w. For x = P_A take a step to D(y) A(w) y. This is a call if y is bare. Otherwise write y = a b, expose (a b) y and append A(w), y. Each recursive exposure strictly decreases the total size of the first two pieces. This argument also handles a free variable in the last piece.

Consequently, if h is in H and h ≡ h t₁ … tₖ with k > 0, all added arguments agree with a bare atom. Replace just the prefix h on both sides by a call reached from h, with index A and extra list U. Advance the left k times. Repeated cancellation gives pointwise agreement of [P_A] repeated k times followed by U, with U followed by the k added entries. In the latter list the first k entries agree with P_A and each later entry agrees with the entry k places earlier. This proves the assertion.

**Classes.** Apply a partial P_A a to a fresh z. Its value D(a) A(z) a has a prefix before a that is a call or has an H prefix D(a). Thus a comparison with h z for h in H would imply a ≡ z by (1), impossible for a closed word by Church-Rosser. In this use of (1) the state can contain z. If a bare atom agreed with a partial or H word, applying both to that atom would compare a partial with an H word. Distinct bare atoms have different βη normal forms.

**Partials.** If P_A a ≡ P_B b, the same z test gives a ≡ b. Replace b by a. We have D(a) A(z) ≡ D(a) B(z). For non-bare a, apply (1). For a = P_C, [C041](../research/claims/C041.md) gives Cⁿ(A(z)) ≡ Cⁿ(B(z)) for some n, with one constant output P_C per step. These are already normal. Selecting the same leaf position of the outer shape gives A(z) = B(z) syntactically. Thus the partials agree precisely when A = B and a ≡ b.

## 2. A partial cannot generate its stored argument

Fix M = P_B a. No tree V(M) over M agrees with a. For V a single leaf the equation a ≡ P_B a would force a to be a partial P_B b with b ≡ a. Then b ≡ P_B b, contradicting descent on the size of the stored word. More explicitly, take the smallest such a and obtain the strictly smaller witness b.

If V has a fork, write V(M) = M Y₁ … Yₖ, k ≥ 1, with each Yᵢ a tree over M. This is an H word. Hence a ≡ V(M) would force a in H. But

    V(M) ≡ a a B(Y₁) a Y₂ … Yₖ.

This would extend the H prefix a by a nonempty list beginning with a itself. Section 1 would force a to agree with a bare atom. This is impossible.

## 3. Disjoint sets of trees for two partials with the same stored argument

Let L = P_A a and M = P_B a, where A and B are different. **No tree over L agrees with any tree over M.** This is stronger than comparing equal shapes.

Suppose otherwise. Choose, among all such pairs, a finite four-rule proof of least height. A leaf against a leaf is excluded by the partial test. Just one leaf is excluded by the classes. Thus we start with

    L X₁ … Xₖ    and    M Y₁ … Yₗ,        k,l ≥ 1,

where each Xᵢ is a tree over L and each Yᵢ a tree over M. In this proof follow head steps up to the first split. Neither side can be probed.

1. If both k and l exceed one, the unchanged last entries Xₖ and Yₗ appear in a strictly shorter proof. This violates minimality.
2. Suppose k = 1 and l > 1. If the left has not stepped, its prefix at the split is the partial L, whereas the right prefix is in H. If the left has stepped, it ends in a, so the right premise gives a ≡ Yₗ, excluded by Section 2. Exchange sides for the other order.
3. Let k = l = 1. If neither has stepped, a split would equate L with M. If just one has stepped, its prefix is in H and the other is partial. Thus both have stepped. The first steps give

       (D(a) A(X₁)) a    and    (D(a) B(Y₁)) a.

   The final a is preserved. The left premise of the first split compares the reached prefixes.

For non-bare a, D(a) is in H. On either side every further head step before or after this split acts only on D(a) or its successors, until the next split of the prefixes. That split must occur, since they are still in H. Its right premise compares A(X₁) and B(Y₁). This is a strictly shorter proof on trees over L and M.

For a = q = P_C, the two prefixes were initially R_C A(X₁) and R_C B(Y₁). After any number of steps each prefix is still a core with some additional copies of q. Its state is still a tree over L or M respectively. Follow the left premise at every split with positive additional counts on both sides. Such a split removes one extra copy from each. Head steps increase one count and apply C to its state. A split with exactly one zero count would equate the partial R_C with an H word. Finiteness therefore forces a split with both counts zero. Its right premise is a strictly shorter proof comparing the two current states. This again violates minimality.

This exhausts the possibilities. In particular the argument takes genuine subproofs. Replacing a reached prefix by a convertible expression inside a minimal proof could have increased its height, so we did not do that.

## 4. Injectivity for every unary tree

Prove the claim by induction on T. For a single leaf there is nothing to show. Otherwise decompose the left spine as

    T(t) = t X₁(t) … Xₖ(t),      k ≥ 1,

with each Xᵢ a strict subshape. If the two prefixes before the last arguments are both in H, (1) gives equality for Xₖ and induction concludes. This always applies when k ≥ 3. For k = 2 it applies unless a generator is bare. For k = 1 it applies to two H generators.

### One argument

Write U = X₁. A bare p applied to U(p) gives a partial, so equality requires another bare and recovers its index by Section 1. For two partials P_A a and P_B b, step once on both sides and cancel to get a ≡ b. By congruence replace b by a throughout the right tree. Apply Section 3 to the two entire trees T(L) and T(M), with L = P_A a and M = P_B a, to conclude A = B. Equivalently, for bare a = P_C one can first apply C041 to the two prefixes after cancellation. This gives Cⁿ(A(U(L))) ≡ Cⁿ(B(U(M))) for some n. These are still trees over L and M, so Section 3 applies to them as well.

For a partial L = P_A a against an H word h, stepping the partial side gives

    (D(a) A(U(L))) a ≡ h U(h).

By (1), a ≡ U(h) and h ≡ D(a) A(U(L)). But U(h) is h with zero or more arguments, hence in H. Replacing a by U(h) on the right expresses h as itself extended by a list containing U(h). Section 1 makes this impossible.

### Two arguments with at least one bare generator

Write U = X₁, V = X₂. Stepping the side generated by p = P_A gives

    p U(p) V(p) → (D(U(p)) A(V(p))) U(p).

For two bare generators step both sides. Both prefixes are in H, so (1) gives equality of the U images and induction concludes.

For p against an H word h, the other side is h U(h) V(h). Cancelling gives U(p) ≡ V(h) and D(V(h)) A(V(p)) ≡ h U(h). Now V(h) is h with zero or more arguments and belongs to H. Cancelling again gives D(V(h)) ≡ h. This extends h by a list containing V(h), impossible.

It remains to compare p against L = P_B a. Expand the right by one step to obtain

    (D(U(p)) A(V(p))) U(p) ≡ ((D(a) B(U(L))) a) V(L).

Cancellation and replacement of U(p) by V(L) give

    U(p) ≡ V(L),      D(V(L)) A(V(p)) ≡ D(a) B(U(L)) a.

Both D(V(L)) and D(a) B(U(L)) are in H. A further cancellation gives

    A(V(p)) ≡ a,      D(V(L)) ≡ D(a) B(U(L)).                  (2)

The left side of the second equality is an application tree over L with at least two leaves. Expand its leftmost L on its first argument as in Section 2. It becomes D(a) followed by at least two arguments, the first being B(Y) for some tree Y over L. In particular B(Y) is partial or in H. If a is non-bare, D(a) is in H. Cancelling one last argument in (2) would extend D(a) by a nonempty list starting with B(Y). This contradicts Section 1.

If a is bare, A(V(p)) ≡ a forces both A and V to be the one-leaf shape and a = p. Indeed any tree over p with a fork is partial or in H. Now U(p) ≡ V(L) = L is partial, so U has the form y Z(y) and the partial test gives A = B and Z(p) ≡ p. Thus Z is the one-leaf shape and U = D. We have L = p p = R_A. The second equality in (2) says

    R_A L ≡ R_A D(L).

Since A is the identity shape, C041 immediately forces L ≡ D(L). This compares a partial with an H word, a contradiction. No injectivity theorem is needed for this identity update.

All cases of the induction are complete. The reverse implication is congruence.

## 5. Consequences and the next comparison

For every A,B and arbitrary closed words s,t in the grammar,

    R_A s ≡ R_B t    iff    A = B and s ≡ t.

After one step on each side, (1) recovers P_A ≡ P_B. Now C041 gives agreement of the two states after applying the same iterate of A. This iterate is itself a unary shape, so Section 4 recovers s ≡ t. Conversely use congruence.

A further consequence is **left cancellation** throughout this grammar. For every fixed word w, w s ≡ w t implies s ≡ t. For a bare atom use the partial test. For w in H use (1). For w = P_A a, take a step on both sides, remove the last a by (1) and compare D(a) A(s) with D(a) A(t). If a is bare use the core result, otherwise use (1). In both cases use Section 4 on A.

The other cancellation direction fails. For the one-leaf shape I put p = P_I. Then p p p ≡ p p p p by one step, while p p is partial and p p p is in H. Thus the proof gives no unqualified right cancellation.

The algorithm of C043 cancelled a common number of diagonal operations to make at least one side an original subtree. Here two different update shapes need not admit any nontrivial common outer part. For example y (y y) and (y y) y have no such part, by counting leaves. Section 4 allows equal outer shapes to be cancelled but does not itself decide comparison of different shapes on different arguments. The results above are ordinary mathematics on this restricted grammar. They do not by themselves supply a full decision algorithm.
