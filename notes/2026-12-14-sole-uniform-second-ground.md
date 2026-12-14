# A forced match cannot end in the outer ground layers

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-second-walk.md) · ordinary proof, part 2

Use part 1 with its lower bounds.
Also take min(m,f)>50B+2dW₀+5
as in the earlier period proof,
where W₀=h+6.
As in [address transport](2026-12-14-sole-uniform-address-transport.md)
put P=X_m, Q=Y_f, D=Y_{f+e}.
Here X_g=K(1,g) and Y_g=K(g+1,0).
Assume P has the smaller minimum
cost to D, allowing equality.
All comparisons are at the tied
ceilings. We will show

    P cannot equal L^t Q for any 0≤t≤df.                     (1)

The case V₁=y is already covered
by the [period proof](2026-12-14-sole-uniform-sibling-period.md#1-ground)
for the required matches. To see
(1) in this case, equality would
give L^{df+d−2−t} P equal to X_f,
which the same proof excludes.
Hereafter take V₁≠y as well as
V₁≠x.

## 1. Reduction to the second slot

Put

    W = H_m(V₁(n₀,n_m)),        w = A*(n_f,n₀),

with the indicated slot evaluations
using the prescribed products.
W is an available high start in
part 1. Its operand cannot be n₀
and no unary is inactive. We have

    L^{d−2}P = C_{1,0}(W),      L^{d−1}P = W.
    L^{df}Q = w.

The right child of C_{1,0}(W)
is A*(W,n₀), a nonstack. The
first d f positions on Q are
the f complete stack blocks on
the rigid w. They display no
zero from position d−1 onwards.
On the other hand P displays a
zero at 2d−3 by part 1 §1.

If equality in (1) held, put
n=df−t. The observation implies
n≤2d−3. Let Z=L^{d−2}w be the
stripped second product there.
Then

    Z ≈ L^{n+d−2}P.

If n≥2 this equates a fresh term
Z with L^{n−1} W, impossible by
part 1 §3. The remaining two
requirements are

    n=1         Z ≈ W,
    n=0         Z ≈ C_{1,0}(W).

Write V=V₁(n_f,n₀).

## 2. A stack in the first slot

If V=n_j then j>0 since V₁≠y.
Here Z=K(j+1,f). At n=0 we would
have L Z ≈ W. Position d−2
on W gives a zero, while d−1
on Z cannot, by part 1 §1.

At n=1 compare the j complete
blocks at Z to the m−1 complete
blocks at W. If j<m−1, after
the j blocks the next slot two
displays a star at Z and a stack
at W. If j≥m−1 then V₁ must be
y^r x for some r≥1, using right
nested powers. Indeed a high
stack result can arise only by
zero actions on x. Thus V₁(n₀,n_m)
is the nonstack obtained by r
actions of n_m on zero, and W
is a U with m blocks displaying
their respective levels in slot
two.

For j=m−1 the last of these m
blocks contradicts the star at Z.
For j≥m, after m blocks W reaches
the stripped result of the r
actions of n_m. This starts a
new run with a zero in slot two,
unless r=1 and the K(m,0) there
is inactive, which cannot match
an exposure either. Z has a star
if j=m and n_m if j>m at that
position. This completes the
stack case.

## 3. A nonstack in the first slot

Let V=σ^p v. Then Z=C_{p+1,f}(v).
At n=1, L W ≈ v would contradict
part 1 §3 since v is fresh. At
n=0 we require both

    W ≈ v,         A*(W,n₀) ≈ D_{p+1}(v,n_f).               (2)

Here D with a subscript is the
delay from [the products](2026-12-14-sole-uniform-brief-products.md#1-products).

Strip all initial unary y actions
in the syntax of V₁, writing it
as y^a(S T) with S≠y. This is
possible since a leaf left over
would give a stack. In S T at
n_f,n₀ the operator S must be
a positive stack. Otherwise it
is a nonstack and L v is its
stripped value, fresh, contradicting
W ≈ v by (1) of part 1. No tree
except y evaluates to n₀ here.
Thus p=a+1 and S is either
y^b x with b≥0 or y^b y with
b≥1.

If S=y^b x, evaluate at W,n₀
instead. S gives σ^b W. Thus
S T is rigid with left child W,
also when C must be opened.
The opening A*(W,n₀) has n₀
first acting on the first slot
and the result acting on W. So
d−1 left steps reach S T stripped,
and d reach W. On the right of
(2), d steps reach the remaining
p layers on n_f. The next slot
two displays a nonstack there.
If p>1 it is the first input
σ v on a rigid second input.
If p=1 the operator n_f at the
head of the innermost layer has
a prefixed result, making the
second product rigid with a
nonstack right child. Either
contradicts the zero on W.

If S=y^b y, the stripped first
slot at W,n₀ is H_b(T(W,n₀)).
Again it is reached after d−1
left steps from A*(W,n₀).
It displays zero in slot two
if b>1 or if T(W,n₀) is a
nonstack. In contrast the first
2d−2 positions on the right
of (2) have no zero. In the
outer layer both inputs are
nonstacks. In the next layer
either both inputs are nonstacks
or the second is n_f and the
first is a nonstack. In the latter
case only the first d−1 positions
are needed. The right child at
the second product is a nonstack
and later slot results cannot
give a zero. This excludes the
observation at 2d−3 on the left.

Finally if b=1 and T(W,n₀) is
a stack, T is a pure right comb
of y's, giving the same stack n_j
at n_f,n₀. Thus v=K(1,j). For
j>0 its slot two displays a star.
For j=0 the slot V₁ at two zero
stacks still gives a nonstack,
since S=n₁ acts on n_j. The
initial zero on that result gives
a prefixed nonstack, so slot two
also displays a star here. This
contradicts W ≈ v and proves (1).
