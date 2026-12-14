# Separating the exceptional zero end

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-third-products.md) · ordinary proof, part 2

Use the assumptions and both
systems of part 1. We need
the following limited conclusion.

**Lemma.** At either of the
following first inputs a, a
layer A*(a,n₀) cannot agree
with A*(a,b) for any b≠n₀.

* In the ground pass take
  a=n_p with p>100(h+2)².
* In the unary pass take
  a=σ^p r for an arbitrary
  rigid r and p>10g. Use g
  from [the prefix proof](2026-12-14-sole-uniform-final-y-prefix.md#3-the-cost-of-testing-a-parameter)
  including the increase of g₀
  in part 1.

Use full openings for the
ground exclusions. For unary
ones use the fixed ground
restriction with full unary
rules. An ambient extra system
can first be collapsed for
necessity. Its special values
are a separate case since they
collapse to n₀. They cannot
match the rigid F child in
the exceptional case, and in
the ordinary case cannot match
n₀ by their sort. This use of
the lemma requires only the
exceptional case on a high
ordinary prefix.

By part 1 it suffices to
consider an exceptional layer
Q(U) and a rigid b. Indeed
the F child of Q(U) is rigid
and (1) applies to every other
operand. Equality would give

    b ≡ F Q(U),
    U ≡ J(J(b,V₁*(a,b)),V₂*(a,b)).                       (1)

## 1. A comb ending in x

Here a=n_p, V₁=y^s x and
U=H_{p+s+1}(V₂*(a,n₀)).
By (1) the right child of
L U equals V₁*(a,b). Thus
s consecutive rights from
it would show n_p, since b
is rigid.

But on the long run U this
child is V₂*(n₀,z) for the
rigid second input z of its
initial block. Through the
calculation on a zero and
opaque z only low stacks
through h are available by
consecutive rights, as in
part 1 §3. If the path reaches
z it needs more than s further
choices to find any stack, as
more than s whole layers remain.
Thus there is no such agreement.

## 2. A comb of y's

Now V₁=y^s y. Write

    D=V₂*(a,n₀),         U=H_{s+1}(D).

D is a nonstack. In the ground
case V₂ contains x y, whose
value is a positive stack
acting on zero, hence a nonstack.
In the unary case the input a
itself is a nonstack. All
products containing a nonstack
remain nonstacks.

The F orbit of b in (1) is
entirely rigid by part 1 (2).
Write B=F U, so

    U ≡ A*(n₀,B),       B ≡ V₂*(a,b).                      (2)

In the first formula B can be
taken literally as D for s=0,
and as D with the layers at
indices s down to one applied
for s>0. The expression is
rigid for s>0. At s=0 the
only remaining possibility
would be D=σ^c u with c>0.
But (1) gives L² U ≡ b, and
this is the first product
of A* at n₀,D, namely D
acting on itself. Its F child
is the c layers ending at D.
They all have nonstack second
input. Thus F^{c+1} on b
would give a positive prefix,
impossible. Therefore B is
rigid in all cases.

Now the first product of
A*(n₀,B) is J(B,B^s B).
By (1) and part 1 (2),

    b ≡ L² U ≡ J(B,B^s B) ≡ Q(f(U)).

Taking L gives B ≡ f(U).
Since B is rigid, F^{s+1}
on the displayed J gives B.
On Q each right step applies
f once more. Hence

    B ≡ Q(f^{s+1}(B)).                                    (3)

## 3. What the periodic equation excludes

By part 1 V₂ contains y x.
Take an eligible x of minimum
left cost ρ, necessarily in
V₂. Use the path of
[the stack construction](2026-12-14-sole-uniform-final-y-cost.md#2-reading-a-positive-block)
or [the prefix construction](2026-12-14-sole-uniform-final-y-prefix.md#2-a-path-which-attains-the-cost)
**inside** V₂*(a,b). These
paths need no extra layers
after b. At a right edge they
use only the products of two
positive stacks or a positive
stack with a nonstack, or
products of nonstacks. All
the inserted layers on the
selected path have nonzero
second input, so (1) of part
1 suffices. By (2) we can
therefore read n_p from B
in the ground pass or a
positive prefix of count p
from B in the unary pass,
with at most ρ left choices.
Allow stripping between choices
in the ground pass. In the
unary pass use paths rigid
until the last choice.

Choose any such observation
with the fewest left choices.
Starting instead at the right
side of (3), the path must
take a left choice. Any initial
number j of rights gives another
Q with rigid right child. The
first L therefore leads to

    f^{s+1+j}(B).

Replace B here by a fresh inert
rigid z. The remaining path
has fewer left choices and at
most ρ+1 consecutive right
walks separated by left choices.
Until reaching z itself, all
openings and tests specialize
literally on substituting B.
In particular repeated openings
of (2) in part 1 cause no
difficulty.

With z in place one cannot
see the required large index.
In the ground pass the initial
measured indices are through
2h+4 and the increase through
(2ρ+3)(h+1) by part 1 §3.
In the unary pass the levels
start through g₀ and increase
by at most g. Thus the path
must have entered B. A count
on a prefix directly on z is
itself low, so in the unary
pass this entry is at a rigid
position. The suffix is a
new observation from B with
strictly fewer left choices,
a contradiction. This proves
the lemma.
