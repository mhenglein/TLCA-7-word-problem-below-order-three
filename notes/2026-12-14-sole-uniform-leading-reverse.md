# Recovering y with a final run of x

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-leading-route.md) · ordinary proof

Take

    A = y V y x … x,     s≥1 final copies of x,

where V contains a nonleaf operator.
Use the notation of [the other
order](2026-12-14-sole-uniform-leading-inject.md#1-the-number-of-right-choices).
In particular 0=n₀, C=y V, and h_i
behaves as a positive stack in G
and as a nonstack in U. We prove
injectivity in both operands of B
at every ceiling of the ordinary
and both separate systems.

In this order P_j for j<s give the
**first** operand a of B(a,b).
Again write F=P₀ and E=P_{s−1}
on the left child of a J. The openings
are obtained by attaching s copies
of a by J to the following terms.

| b | Term before attaching a |
|---|---|
| Nonstack | J(C(a,b),b) |
| Positive stack | J(t,B(t,b)) |
| Zero | J(u,B(u,Q)) |

In the middle row t=D(–,0,j,V(a,b))
at b=n_j, and t=R(I_i(V(a,b))) at
b=h_i. Thus F(t)=0 in the ordinary
case and t is inert at the special
stack. In the last row

    V(a,0)=σ^p u,    Q=D(u,1,p+1,0).

Hence Q=0 for p=0, otherwise Q is
rigid with F(Q)=σu. As in the other
order all openings preserve the
arguments, specialize literally and
have the required sort and bounds.

## 1. Positive stacks

Suppose two B terms agree. By F we
can use the same first argument a in
equality calculations. Keep the
original representatives in the
induction on reducts below.
When the second arguments do not
already agree, both B roots must
open. Compare the J terms in the
table after s left choices.

The positive and nonstack rows cannot
match. Indeed E forces the nonstack b′
to agree with B(t,b), hence be rigid.
But then t agrees with J(b′,V(a,b′)).
This is impossible both at the inert
R and at F(t)=0 since V(a,b′) is a
nonstack.

For all comparisons with at least one
positive stack use induction on the
height of a common reduct. At a
surviving B use its arguments. In
a comparison with another positive
stack the two E values B(t,b) and
B(t′,b′) have a smaller common reduct.
Use induction there. Opposite the
zero row the second value is B(u,Q).
For Q rigid apply the exclusion just
proved. For Q=0 use induction. This
proves the assertion about positive
stacks, including special stacks in G.

Two nonstacks give their second
arguments by E. Two zeros agree.

## 2. Zero against a nonstack

Suppose these rows match. By E the
nonstack agrees with w=B(u,Q), so
is rigid. With c=V(a,w) we obtain

    u ≈ J(w,c),    F(w)=u,    F(u)≈c.

In particular if L takes an exposed
left child then F(L(u))≈u. Choose a
representative of u of minimum tree
height. It cannot be J since the last
choice would give a smaller representative
of u. Thus it is an active B(c_*,d)
where c_*≈c. At s≥2 its F after L
would be c_* and we would have u≈c,
contrary to strict descent by F. So
s=1. If d is a nonstack the same
choice gives d, impossible by minimality.

In each of the two remaining cases
let v be the left child in the
appropriate row of the table for
B(c_*,d). Since F(L(u))≈u the right
child in that row agrees with u.
Its F gives v, hence

    v ≈ c,      w ≈ J(c,u).

In particular c is rigid. But w=B(u,Q)
has left child c up to equality.
Its opening gives there a J with
rigid right child, namely Q at p>0
and a nonempty list at p=0. Thus
v cannot be the positive row head,
where it is inert or F(v)=0. So
d=0 and

    c ≈ strip V(c,0).

If p>0 then F(c)≈Q and F²(c)≈σu.
Stripping and F return to c, impossible.
Thus p=0 and w=B(u,0). Its opening
gives F²(c)≈strip V(u,0).

Define λ by counting successive F
and positive prefix strippings until
neither applies. This is finite on
each literal term and invariant under
equality. For a fixed rigid expression
T with a rigid variable z, λ(T[z]) is
constant or a fixed integer plus λ(z).
Indeed the choices on the literal
syntax either stop or reach a variable.
The stripped result of V(z,0) is such
an expression, since the products on
rigid inputs never test their contents.
But λ(u)=1+λ(c), so

    λ(strip V(u,0)) ≥ λ(strip V(c,0)) = λ(c).

This contradicts λ(F²(c))=λ(c)−2.
The comparison is impossible, completing
injectivity.

## 3. Finding a positive stack

At a J whose class has a B presentation
with positive second stack b, take E.
The result is a literal proper subterm
agreeing with B(t,b) by the table.
If it is J, repeat. The height strictly
decreases, so eventually a literal B
is reached. Its second argument must
be b itself by injectivity. In particular
even a large positive b occurs literally
in the original J. The same holds for
a special stack in G. At the zero row
we only need a constant of level zero.
These observations will suffice for
[the joint bound](2026-12-14-sole-uniform-leading-project.md).
