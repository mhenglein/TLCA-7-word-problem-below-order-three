# A small square with no small child on either side of the shift

15 December 2026 · [#432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [decision](2026-12-15-sole-intact.md) · ordinary proof

This example distinguishes a small representative of the
**whole** mark from a small literal J representative.
Use the [ground and unary products](2026-12-14-sole-uniform-spaced-products.md)
with the last operand B y. Put

    C(x,y) = ((x x) (x (x y))) ((x (x (x y))) x),
    V₁ = V₄ = y,    V₂ = C(x,y) C(y,x),    V₃ = (x x) (x (x y)),
    B = y V₁ V₂ V₃,    W = B y,    A = W W,    P x y = x A.

This has d=5. It satisfies the first two tests since B has
three applications on its left spine and its eligible x's
are already in the earlier slots with no greater cost there.
The two y positions violate the old third test.

In either pass take the ordinary system at a sufficiently
large fixed ceiling H=i. For m=i and m=i−1 put

    ground     b_m = n_m,        M_m = E_m,
    unary      b_m = σ^m z,      M_m = U_m(z),
    v_m = W*(n₀,b_m).

Use the inert rigid z and the [uncompiled U opening](2026-12-14-sole-uniform-spaced-unary-system.md#1-two-systems)
in the ordinary unary system. Choose i
past the smallness margins for i−1 as well, including the
fixed ground levels in the unary pass. Both M_m are active.
They open literally to J(v_m,v_m). Moreover on **any** rigid
end v_m, the first product of a layer with any first input
is this same J(v_m,v_m). Thus the old repeated mark moves
to the preceding repeated mark by changing the special
index's interpretation at the lowered floor. Each whole
term has a T_m representative, namely M_m.

**Neither v_m has a T_m representative at H.** In fact neither
has a T_i representative there. In both systems

    F v_m = b_m,
    F L v_m = σ E_{m+2}        on ground,
    F L v_m = σ U_{m+2}(z)     in the unary system.

The left child is B*. Its last operand V₃ is attached to a
rigid operator. On a positive stack the first product has
count one and the second is rigid. On a prefixed nonstack
both are rigid. Now x x gives n₁ and x (x y) adds two to
the high input, proving the display.

Every mark of either type in the respective pass has
**rigid** F. For E or U it is J(B*,b), for G a J at the
first layer and for Z the nonempty right delay. Consequently
a small representative of v_m would be unmarked since b_m
is not rigid. Its left child would have a small representative
by unmarked closure. This representative too must be
unmarked since its F has count one. Its right child would
then have a small representative. Stripping gives one for
E_{m+2} or U_{m+2}(z). But m+2>H and that root is free.
A common reduct can have this free root only from the same
root, since every active rule has a J opening. The index
exceeds i, a contradiction.

Thus no literal small J presents either square. In particular
one cannot project arbitrary small representatives through
the hit. This is compatible with the [complementary child
argument](2026-12-15-sole-intact-child.md). A small unmarked
presentation all the way to the earlier complementary slot
would already make the child small in a fixed-ceiling
comparison. Here the collision is an exact subterm equality,
not a claim that such an enclosing presentation exists.

## Two divergent controls

For this letter, and indeed every letter in the new theorem,
take T=(P P) P. The pairs

    T  and  P A(P,P)        equal,
    T  and  P T             unequal

have two divergent inputs each. All three are nonstacks as
literal words, since A contains a fork as operator.
[C048](../research/claims/C048.md) rules out βη normal forms.
The first pair takes one weak contraction (two β steps). In the second pair
the products are σ K(1,0) and σ² K(1,0). No rigid equation
changes those counts. Exactness and [C121](../research/claims/C121.md)
give the negative answer for full βη conversion.
