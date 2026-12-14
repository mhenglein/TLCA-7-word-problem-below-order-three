# A free calculation at P x y = x (y (x x))

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-brief-route.md) · ordinary proof

For this fixed binary letter equality
is decidable by **literal comparison**
of two finite values. This is the
exception to [the table](2026-12-14-sole-uniform-brief-counts.md)
at (1,1). Neither word is required
to normalize.

## 1. Values and words

Use n_i=P^i P with n₀=P, and
σv=P v on words. Write Ω=n₁ n₁.
The contraction

    (σa) v → a (v (a a))

gives Ω→σΩ. In particular

    Ω v ≡ Ω (v E₀),       E₀=Ω Ω,     E₁=Ω E₀,            (1)

where ≡ is weak conversion. At v=Ω
this gives Ω E₁≡E₀. It would be
incorrect to infer Ω E₀≡E₀ from
that step.

Use stacks n_i, a distinct symbol
Ω with σΩ=Ω, and ordinary nonstacks
σ^p r for p≥0 and rigid r. The rigid
terms are the two distinct constants
E₀,E₁, applications J(r,v) with v
any value and unary L_p(r) for p≥0.
L_p(r) represents Ω (P^p r).
The other representatives are as
above, with J representing application.
There are no equations on rigid terms.

Write J*(r;D) for successive J with
the entries of a finite list D
from left to right. Write v⋆D
for the analogous fold using the
product of values. Either empty
fold gives its initial value.

## 2. Squares of ordinary nonstacks

For rigid r define S₀(r)=J(r,r).
Write D_p(r) for the list

    S_{p−1}(r), …, S₀(r).

For p>0, abbreviating D_j(r) by D_j,
define

    b = J*(S_{p−1}(r);D_p),
    c = J(r,b),
    S_p(r) = J(r,J*(c;D_{p−1})).

All indices on the right are smaller.
These represent the squares of σ^p r.
Indeed p contractions of (P^p r) v
give r applied to v followed inside
the argument by the p corresponding
squares, in decreasing order. For
v=P^p r, the first inner application
uses P^p r on the rigid square at
p−1. Peeling these p prefixes gives
exactly c by the same expansion.
The remaining p−1 entries attach
by J. This proves the assertion
by induction.

## 3. Reading the argument of Ω

Put C_p(r)=J*(E₀;D_p(r)). Define F
on rigid terms by

    F(E₀)=E₁,   F(E₁)=E₀,
    F(J(r,C_p(r))) = F(r)      at p=0,
                   = L_p(r)    at p>0,
    F(t)=L₀(t)                 otherwise.

At a J the right child can have at
most one such p. Count left J steps
until the first different constructor,
require E₀ there and check the entire
formula literally. The only recursive
call on F is at a proper subterm.
By §2 and the contraction with p
prefixes, J(r,C_p(r)) represents
(P^p r) E₀. Hence (1) and induction
justify F(t) as a representative
of Ω applied to t. The special E₁
clause is needed at v=Ω in (1).

Use a sequence G_i representing
n_i n_i, about to be defined. Write
B_i for the list G_{i−1},…,G₀.
Use

    Ω · Ω = E₀,
    Ω · r = F(r),
    Ω · σ^p r = L_p(r)                 p>0,
    Ω · n_i = L₁(J*(E₀;B_i)).

The last clause uses (1) at n_i.
Indeed n_i E₀ reduces up to conversion
to σ J*(E₀;B_i) by the same expansion
at the stack n_i. This also applies
at i=0.

## 4. Computing the stack squares

Put G₀=n₁ and G₁=Ω. Suppose G_j
known for j<m with m≥2. To define
G_m, first allow stacks through
operator or operand index m in
the following calculations, using
only lists B_j with j≤m.

For rigid right arguments s put

    n_j · s = σ J*(s;B_j),
    (σ^p r) · s = J(r,J*(s;D_p(r))).

The Ω case was given in §3.
Now for every p≥0 put

    (σ^p r) · v = J(r,v⋆D_p(r)).

All the operands in this fold are
rigid. When the initial v is n_j
the first result, if needed, is
singly prefixed. All ordinary
nonstack operators give rigid
results. This agrees with the rigid
right case because a rigid operator
attaches J. It also gives S_p(r)
literally on the square by §2.

Use n₀ · v=σv always. At 1≤i≤m
and v either Ω or an ordinary
nonstack set

    n_i · v = σ J*(v · G_{i−1}; B_{i−1}).

The first product here gives a rigid
result, with the only possible stack
argument G₀=n₁. These clauses agree
with the previous ones on rigid v.

Now define

    G_m = σ J*((n_m · G_{m−1}) · G_{m−2}; B_{m−2}).

Indeed G_{m−1} is Ω or a singly
prefixed nonstack. Thus n_m · G_{m−1}
is singly prefixed. Its next product
is rigid. This proves the shape
induction as well as finite computation
of each G_m. Each stage extends the
earlier clauses literally. In particular
unbounded occurrences inside the rigid
parameters do not require evaluation
as new stack inputs.

Each such definition represents the
claimed application on words. For
the two operator families with a
list of squares use successive
contractions as in §2. In computing
G_m the required squares on the
word side are exactly the earlier
ones. All intermediate products
already have the asserted realization
including §3 with lists of known
squares. This proves the induction
on word representatives too.

## 5. Two stack inputs and exactness

Obtain the G sequence on demand.
The remaining products are

    n_i · n_j = σ J*((n_j · G_{i−1}) · G_{i−2}; B_{i−2})   i≥2,
    n₁ · n₀ = n₃,    n₁ · n₁ = Ω,
    n₁ · n_j = σ(n_j · n₁)                                 j≥2.

For i≥2 the first operand after
the product n_j · G_{i−1} is an
ordinary nonstack or Ω, even at
j=0. Its next product is rigid.
The j≥2 case in the last row uses
the first row. These formulas
realize the same finite expansions
on words. They give G_i on every
stack square by construction.

In all cases we have literally

    n_i · v = σ(v⋆B_i),
    (σ^p r) · v = J(r,v⋆D_p(r)).

At i=1,v=n₁ the first equation
uses σΩ=Ω. Prepending a square to
either list and using the literal
square calculations proves

    (σa) · v = a · (v · (a · a))

for stacks and ordinary nonstacks a.
At a=Ω this requires Ω · v to equal
Ω · (v · E₀). On v=σ^p r use
J(r,C_p(r)) and the two trimming
clauses. On a stack use the singly
prefixed result with argument
J*(E₀;B_i) in §3. On Ω itself
use Ω · E₁=E₀. Thus evaluation
preserves every weak contraction
literally. The representative proof
gives the converse. By [C121](../research/claims/C121.md)
this decides unrestricted βη on
all input pairs.

As one check, the values of Ω Ω
and Ω (Ω Ω) are E₀ and E₁. They
are inequivalent. The value of
Ω (Ω (Ω Ω)) is E₀. Both signs
therefore occur among words
containing Ω.
