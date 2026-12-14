# Finishing with finitely many one-parameter equations

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [one cut](2026-12-14-sole-uniform-layer-retain.md) · ordinary argument, part 5

This step works for every A of
[part 1](2026-12-14-sole-uniform-layer-values.md).
The finite bound on levels still
permits infinitely many arguments
in each position of B. We give a
translation using only ground and
unary names. It suffices to capture
every bounded proof in the full
system and to be sound there.

## 1. The translation

Use ordinary J, stack symbols and
prefixes. For now write the families
without any bound. Introduce

* constants K_{ij} for i,j≥0,
* unary names U_{i,p} for i,p≥0,
* unary names C_{p,j} for p>0,j≥0,
* unary names S_p for p>0.

All unary parameters are rigid. On
values in this new syntax define
a layer operation B* by

    B*(n_i,n_j)          = K_{ij},
    B*(n_i,σ^p v)        = U_{i,p}(v),
    B*(σ^p u,w)          = A*(σ^p u,w).

Here A* denotes evaluation of A
by the products below. Make one
change inside A*. At each **syntactic**
bottom x x or y y on an assignment
σ^q v with q>0, use S_q(v). This
includes a possible first y y.
There is no test of equality on
two arbitrary operands.

Write D* for D of part 1 with B*
in place of B. Use these products
in A*.

    n_i · v       gives σ D*(–,0,i,v),
    σ^p u · n_j   gives C_{p,j}(u) when p>0,
    σ^p u · v     gives J(u,D*(u,0,p,v)) otherwise.

In the last line the same product
at p=0 always gives J(u,v).
These are instructions to construct
terms, without any rule openings.
Translate ordinary values by T,
keeping the old leaves, J and counts,
replacing B by B* after translating
its two inputs.

### Finiteness of each computation

First define products on two nonstacks
by induction on the sum p+q of their
prefix counts. All such outputs are
rigid, and so are all nonleaf subtrees
computed in A* on two nonstacks. The
case p=0 is direct. In D* for p>0
each layer uses A* on an operator
of count k<p and a nonstack with
count either q or zero. Every product
at a mixed bottom in this A* uses
sum at most k+q, and a repeated
bottom uses a name or direct J.
At another application at least
one argument is rigid and the other
count is at most max(k,q). Thus
all recursive calls use smaller
sums. This proves the claims and
also defines A* for any two nonstacks.

A stack operator uses only K and U
in its nonempty D*. A nonstack operator
on a stack has direct clauses. Thus
any A* can now be computed. This
also defines D* on a stack end with
rigid q in D*(q,–,–,–). The innermost
layer then uses the mixed A*, the
others use two nonstacks. The spine
of A* has the same product sorts
as in part 1. A designated square
on a nonstack is rigid.

## 2. Equations and bounds

For each name use the following opening.

    K_{ij}      → A*(n_i,n_j)
    U_{i,p}(v)  → A*(n_i,σ^p v)
    C_{p,j}(u)  → J(u,D*(u,0,p,n_j))
    S_p(u)      → J(u,D*(u,0,p,σ^p u))

In the first two lines the root is
literally J by the rigid spine before
the final slots. Each expression on
a parameter is a fixed context.
At U, the initial product has left
child v or is C or S on v. The
remaining products on that rigid
result attach J. Thus following
the left children to v uses literal
J and possibly a single C or S
with direct left parameter. Naming
B on a nonstack first argument
and a stack second argument directly
could lose that path. This is why
C stores a whole product.

Let m=H₀+h be the level bound from
[part 4 §7](2026-12-14-sole-uniform-layer-retain.md#7-computing-the-bound).
Use **all** openings with indices
through m+h+1. Include other symbols
of the translated inputs and those
finitely many right sides as free
where they have no such opening.
Equivalently one can increase the
finite alphabet by any needed free
symbols. The decision of [the finite
lemma](2026-12-14-sole-uniform-spines.md)
applies to this syntax and the stated
paths, including a free last name.

## 3. The two implications

For soundness decode K and U as the
indicated B layers and C and S as
their ordinary products from part 1,
on decoded parameters. This applies
also to the free names. Every compiled
product decodes to the corresponding
ordinary product up to full equality.
Every B* decodes to the B layer up
to full equality. To verify these
statements use the construction order
of §1. At a layer on nonstack inputs
use the B equation after the smaller
product checks. At a designated square
decoding gives the product directly.
At a mixed A* use the now defined
products. In particular the D* lists
decode to the D lists. This proves
that all four rules hold in the full
system and that decoding T returns
the original class.

Conversely consider the two reductions
to a common reduct within levels m.
For every opening B(a,b) on the way,
translate the computation of A(a,b).
On translated operands the translated
product and the product of §1 are
literally identical except at a
positively prefixed operator on a
stack, where the C equation identifies
them. Indeed expanding the **definition**
of T on a D list gives D* literally.
A designated replacement additionally
uses the S equation. All operand root
levels within the evaluation of A
are at most m+h, since only a zero
operator can increase a level above
one and it adds one. Translation
preserves those root sorts and counts.
Thus the needed C and S equations
are present. This gives the compiled
A* on translated operands. At a
stack first input the K or U equation
is also present. At a nonstack first
input this A* is already the defining
expression for B*.

The comparison under surrounding
constructors is valid because every
B* on fixed sorts and counts is a
fixed context on the stripped arguments.
Hence each step translates to equality,
and the two translated inputs agree.
If extra free symbols occur inside a
translated intermediate term they
cannot affect this implication. Enlarge
the alphabet temporarily to include
them without rules. The finite system
admits common reducts by the same
parallel argument as in part 1. Forward
reductions from the translated inputs
stay within the original finite alphabet.

This proves the [decision](2026-12-14-sole-uniform-layer.md).
Computing all the terms literally can
be expensive. No complexity bound
beyond effectivity is asserted.
