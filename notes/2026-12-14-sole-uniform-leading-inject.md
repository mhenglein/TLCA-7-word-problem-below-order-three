# Recovering x with a final run of y

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-leading-route.md) · ordinary proof

Take

    A = y V x y … y,    s≥1 final copies of y,

where V contains an application with
a nonleaf operator. Write 0 for n₀.
We prove injectivity of B(a,b) in
both operands in the ordinary and
both separate systems of
[the layer presentation](2026-12-14-sole-uniform-layer-values.md),
at arbitrary ceilings. Use ≈ for
the chosen equality. For the product
test call h_i a positive stack in G
and a nonstack in U.

## 1. The number of right choices

V always gives an ordinary nonstack.
A nonleaf operator cannot be 0, so
its product gives a nonstack, and
nonstack results propagate. Write

    C = y V,       C(a,b) = σ^q t,       t rigid.

Thus q=0 at a nonstack b, q=1 at
a positive stack, and at b=0 we have

    V(a,0)=σ^p u,   q=p+1,    t=u.

Here p can depend on a. At a nonstack
a there is no large root level inherited
by V. Indeed for any a, with b=0,
an unbounded root count would require
a right comb. Counting the products
since the last nonzero operator gives
p≤height V. Hence q≤h where h is
the height of A.

The opening of B(a,b) is

    J^s(J(t,D(t,0,q,a)),b),

where J^s attaches s successive copies
of b. This is rigid and keeps both
operands. All sort, level, specialization
and common reduct arguments in part 1
of the layer proof still hold. Use
[the repeated choices](2026-12-14-sole-uniform-repeat.md#1-all-the-repeated-observations)
P_j at j<s, including F=P₀. On J
write E for P_{s−1} of its left child.
At B take E only after an actual opening
for the moment. On that opening

    F=b,      E=D(t,0,q,a),       F^q E=a.

The last identity holds since F(B(c,d))=d
even when the root is inactive. Each
P_j when defined decreases the minimum
tree height of a representative strictly.
So does stripping a positive prefix.
On two equal J terms E is preserved.

For equal B roots we have equal b by
F. A common surviving B gives equal
arguments, so consider equal openings.
We may use the same b on both sides
by congruence. At the same q the last
identity suffices. For different counts
we need b=0. Use primes on the shorter
side. Then comparison after s left
choices and of the resulting J children
gives

    u ≈ u′,    a′ ≈ D(u,p′+1,p+1,a).                  (1)

In particular a′ is rigid.

## 2. What a longer count can mean

Write V=y^λ(U W), removing all initial
y operators down the right branch. Then
U is x or a nonleaf. In case U=x,
W is not a right comb. The following
description also shows that at every
nonstack first input the count is
constant and minimal.

* At U=x a nonstack operator gives a
  rigid product, p′=λ. A positive stack
  gives p=λ+1, while 0 gives p≥λ+1.
* A nonleaf U cannot be 0. A stack
  result requires U a right comb
  with every operator 0 and final
  operand a stack. On a nonstack a′
  this requires only y in U, and
  then the count never varies. For
  a change we thus need U(a,0) a
  positive stack and U(a′,0) a
  nonstack. Here p′=λ, p=λ+1.
  Necessarily U=y^t x for t≥1 and
  a a stack, or U=y^t(x R′) for t≥0,
  a=0 and R′ a right comb.

In both cases a longer count requires
a stack a. A special stack operator
giving the longer count would give u
with inert R root, against a literal
J at u′, impossible.

We can already use the following
strict descent **before** knowing
injectivity. At a B with b nonzero
every B presentation has the same q.
The same holds if its first argument
is an ordinary positively prefixed
nonstack and b=0. Indeed it would
have the minimum count, yet (1) forces
the shorter argument to be rigid. In
either situation, on any representative
of this class take the literal first
operand at B and F^q E at J. These
give a single class by common reducts
and the equal-count argument. Each
is a proper subterm. Consequently
the choice, denoted X here, decreases
minimum height strictly. In (1) X
gives σ^{λ+1}u from a′. In particular
u is strictly smaller than a′.

## 3. An initial x operator

Here U=x, so

    u ≈ u′ = J(a′,W(a′,0)).

Write d=W(a′,0), an ordinary nonstack.
In particular F(u)≈d. Choose a smallest
height representative of u. It cannot
be J because its left child would be
a′ up to equality. It must be B(c,d)
up to replacing d by an equal value.
It is active and has the opening

    J^s(J(C(c,d),c),d),

with c of strictly smaller minimum
height than u. Therefore F of the left
child of u gives d at s≥2 or c at s=1.
By (1) that value is

    D(u,λ+2,p+1,a).

If nonempty this list admits X and
stripping back to u, impossible.
Thus p=λ+1. The value is then a
stack a. We need s=1 and c≈a.

At a positive ordinary stack n_j
the actual u would be B(0,w) with
w=D(–,1,j,W(a,0)). Here w≈d by F.
Its opening has F of the left child
equal to 0, impossible. Thus a=0.
Now

    J(C(0,d),0) ≈ a′ ≈ B(σ^{λ+1}u,0).

Compare left children twice using
the opening on the right. Writing
v=σ^{λ+1}u, this gives

    strip d ≈ strip V(v,0)
            = J(u,D(u,0,λ+1,W(v,0))).

At the displayed J, taking F then X
recovers u. Indeed the second input
of the first B in that list is rigid
or W(v,0), always a nonstack. This
contradicts strict descent from u
through d. This use of two left
children is important. In the first
display u′ has a′ on its left, and
there is no general decrease for an
exposed left child.

## 4. A nonleaf U

Here p=λ+1. Put v=σ^{λ+1}u, and
U(a,0)=n_j with j≥1. We have

    a′ ≈ B(v,a),       u = B(0,w),
    w=D(–,1,j,W(a,0)),     u ≈ u′=J(l,D(l,0,t,W(a′,0))).

Here l is a′ for U=y^t x, and
J(a′,R′(a′,0)) for U=y^t(x R′).

### U ends at x

We have t≥1 so w≈F(u′) is rigid.
The left child of u must agree with
a′, whose F is a stack a. At s≥2
that F would be w, impossible. At
s=1 it is 0, so a=0. As before,

    J(C(0,w),0) ≈ a′ ≈ B(v,0).

Comparing left children twice gives

    w ≈ strip V(v,0)
      = J(u,D(u,0,t+λ+1,W(v,0))).

Now F then X recover u since the
list has length at least two. But
F(u)≈w strictly decreases height.

### U has x as operator

Here a=0. Two left choices from u
give a′ up to equality. Write L for
an exposed left choice. We have

    L²u ≈ a′ ≈ B(v,0),        F(a′)≈0.

All terms built at (a,0) on the
longer side, in particular w, contain
no special symbols. At s≥2 apply
P_{s−2} to the comparison. The right
side gives 0. The left gives E on
the opening of B(0,w), which is a
nonempty list if w is a stack. Thus
w must be a nonstack. At s≥3 the
value F(L²u)=w is then impossible.
At s=2 we have L²u=J(C(0,w),0).
Its P₁ gives F(C(0,w)), which is a
nonstack since it is V(0,w) or a
nonempty list ending there. But
P₁(a′)≈0.

Finally take s=1. If w is a nonstack,
L²u=C(0,w) gives the same contradiction
by F. At w=n_i with i>0 we have
L²u=D(–,0,i,V(0,w)), whose F is again
a nonstack. At w=0 the value L²u
is strip V(0,0)=u, impossible since
u is strictly smaller than a′.

This proves injectivity, and uniqueness
of q, in all the stated systems. We
will use the [resulting choices](2026-12-14-sole-uniform-leading-project.md)
in proofs only. The algorithm need not
find B presentations of J terms.
