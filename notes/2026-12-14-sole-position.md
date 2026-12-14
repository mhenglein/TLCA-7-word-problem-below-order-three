# Moving the repeated request

14 December 2026 · [A265](../research/approaches/A265.md) · ordinary proof

**Theorem.** Fix T=(y x) y as a body tree, not another combinator. Set P x y=x A(x,y), where

    A(x,y)=y x x v₁ … v_m T w₁ … w_n,

and every v and w is x or y. For all m,n≥0 and both finite closed P-words, full βη conversion is decidable uniformly in the lists.

For n=0 see [the right-path calculation](2026-12-14-sole-mixed-orbit.md). Use its notation. Here is how to handle n≥1. The next request now has the address

    π = R Lⁿ R.

The address has no nontrivial cyclic symmetry. This fact replaces the test for the two positions used when n=0.

## Changes to the equations

Keep the product and all three kinds of equations with the new A. Every additional application has rigid left operand, so totality and the proof using representatives are unchanged. In each H layer the old v gives way to A(n_t,v), now with n additional arguments. All use J. The rigid body of each positive K equation acquires n further J nodes on its left spine, with stack arguments. The same holds in the zero column after appending σFᵢ. Thus elimination of positive K, the finite set of F indices and the bound by Y nesting still apply. In a Z rule each extra argument in A(a,n₀) is a or n₀. In a layer A(σᵗr,v) it is σᵗr or v. This makes copies but introduces no extra Z or Y symbols. In particular closure under subterms and opening only F and Z at roots is still finite.

The positive rule becomes

    Yⱼ(r) → J(r, J(Dⱼ(r),Yⱼ(Hⱼ(r))) w₁' … w_n'),

using J for the applications, w' equal to r or nⱼ, and Dⱼ computed as before with the new A. Thus the only new Y is at π. At every turn on that path, the other child has strictly smaller Y nesting than the starting request, including the fixed weights for F. The side trees contain copies of r and constructors only.

A left observation block U_t has length d=m+n+3, begins with the n reversed observations for the w list, then a star at T, the m reversed observations for v and t,t. A letter x gives t and y gives a star. At F₁ the repeating block acquires n initial zeros before the old block. It still has length d−2 with no positive index. Hence the same observation proof works. A shift by d and d−2 forces a shift by two, incompatible with repeating U₀ which has two consecutive zeros and a star. In particular no positive iterate of Hⱼ fixes a rigid parameter up to equality. Two Y roots are equal precisely at equal indices and equal parameters up to congruence. Project through π and then L instead of through R R and L.

## Matching an address

To compare Yⱼ(r) with t, follow repeated copies of π in both trees, opening a named root to J when necessary. At the beginning of each copy, if the opposing root is Y, use the two-root test and stop. At each child choice record a comparison of the siblings for later. If a required J is missing, reject. If the opposing term at a copy boundary repeats literally, reject. Indeed equality would equate the parameters at the two boundaries, contradicting the strict change under every positive iterate. A matching stop with two Y roots is necessary and sufficient together with the recorded comparisons by projection and congruence.

Why must this search stop? On the opposing side the Y nesting cannot increase. An encountered Y at an interior position of π starts out of phase. Its own path to the only new Y is π. The sequence of choices from this position agrees instead with a nonzero rotation of π. The cyclic word has exactly one adjacent R R, using the end and start since n≥1. No nonzero rotation preserves that pair's position. Before completing this new request the walk must therefore enter a sibling, strictly decreasing the opposing nesting, or fail to find a J. Thus indefinitely many such encounters are impossible. After the last one, finite closure under opening only F and Z and taking children forces repetition at a copy boundary.

All recorded comparisons and the last parameter comparison have smaller total Y nesting. Use these answers in the same finite least table as in [the earlier proof](2026-12-14-sole-mixed-orbit.md#5-a-terminating-comparison). Its common reduct induction is unchanged. This proves the claim. ∎

If T occurs twice, one of the siblings can contain an equally deep Y. The decreasing argument for each recorded comparison then fails. That is a limitation of the proof. It gives no negative answer for a larger family.
