# No finite set of exceptional unary arguments

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-cancel-route.md) · ordinary counterexample

There is **one fixed letter at a positive tie**
with the following property. For all p≥2 and
0≤k≤p−2, in the single formal opening of Z_p(z)
there are at least **2^{p−1−k}−1** pairs
of rigid subterms, each
pair equal on exactly **one** class of rigid
arguments and unequal on the fresh variable z.
All those classes are distinct. Both members
of every pair have the same right child σ^k z.
This holds with **all** rules active, even for
arbitrarily large k.

Thus one cannot extend the
[finite cancellation lemma](2026-12-14-sole-uniform-spines.md)
by choosing a fixed finite set of exceptional
classes for all unary templates. Even the number
of exceptions needed in one opening is unbounded.
The finite lemma itself uses finitely many
templates and is unaffected.

## 1. The letter and the products

Use the exact [two-square products](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself)
for P x y=x A with

    A = y x V₂ V₃ V₄ V₅,
    V₂ = ((y² x) y) ((y y) (y³ x)),
    V₃ = x (y y),
    V₄ = x ((y y) y),
    V₅ = (x x) (x y).

Powers are right combs. Keep the designated S
for y y on a positively prefixed nonstack,
and use the ordinary product at x x.
Equivalence ≈ means existence of a finite
common reduct in the full presentation.
A fresh rigid z is inert. Use literal subterms
of the result **before** expanding further names.

The [two rows](2026-12-14-sole-uniform-both.md#3-numerical-test-for-both-columns)
give C=0, A₀=1, R=1, G=2. At E, y x gives
(j,0) and V₅ gives (1,j+1). The remaining
high records do not raise either maximum.
At F the two pieces of V₂ give (i+1,0)
and (1,i+2). Neither V₃ nor V₄ nor V₅
raises these maxima. In particular
A₀=C+G−R>0. The [two-part test](2026-12-14-sole-uniform-slices.md#1-a-test-directly-on-the-letter)
leaves this letter unresolved. Both F maxima
are in V₂ only and the unique F zero-column
maximum has just one operator step from the
entry with saturated length at f=2, so the
turn test fails at C=0.

## 2. Many pairs in the same opening

Write D=K(1,0) and define, for binary strings t,

    g_ε = S₁(D),
    g_{0t} = J(g_t,g_t),
    g_{1t} = J(J(g_t,g_t),g_t).

We claim that for k+|t|≤p−2 the following
two terms both occur in the Z_p(z) opening.

    B_{t,k}(z) = J(g_t, σ^k z),     C_k(z) = J(z, σ^k z).

Here are the literal containment details.
For two nonstacks an ordinary product keeps
both stripped rigid inputs as subterms.
If the operator is rigid this is immediate.
Otherwise for (σ^m u) · v, m>0, u rigid,
the product keeps A*(σ^{m−1}u,v) as well.
Indeed that layer is rigid and the formula
iterates on it down to the J with u on the
left. In any two-nonstack layer the first
spine product is rigid and subsequent arguments
are attached by J. The first product retains
the stripped v on the left. This also proves
retention through enclosing products, including
the x x products used below.

Put a_l=σ^l z. The opening is

    a_p · A*(a_p,n₀).

The first spine product of its inner body
is a_{p+1}. The value of V₃ there is a
nonstack since (y y) gives n₁. For V₂ the
left factor gives a Z and the right gives
a prefixed U, so their product is rigid.
Thus V₄ is attached to a rigid spine.
On this assignment ((y y) y) gives σD,
hence V₄ supplies a_p · σD. The opening
therefore contains the layer A*(a_{p−1},σD).
In that layer V₃ gives a_{p−1} · g_ε by
the designated square. Thus

    A*(a_{p−2},g_ε)

occurs. Whenever the layer A*(a_l,g_t)
occurs with l>0, all three layers

    A*(a_{l−1},g_t),    A*(a_{l−1},g_{0t}),    A*(a_{l−1},g_{1t})

occur. Use the x y inside V₅ for the first,
V₃ with its rigid square for the second and
V₄ with the extra y for the third.
The x x in V₅ here yields a rigid operator,
so that the x y product is attached unchanged.
Use the first choice for any spare layers
and read the bits of t from right to left.
This proves occurrence of A*(a_k,g_t)
for every k+|t|≤p−2. Its first spine product
is B_{t,k}(z).

In the same layer x x in V₅ gives the ordinary
product a_k · a_k. At k=0 this is C₀(z).
At k>0 it contains A*(a_{k−1},a_k). Use
x y in V₅ repeatedly on these layers to
reach A*(z,a_k). There x y gives C_k(z).
This proves both occurrences without expanding
any S, U, Z, Q or K below the opening.

## 3. Distinct singletons

No J(v,v) can equal g_ε. The opening of g_ε
is J(D,A*(D,σD)). Its two children are
inequivalent. The opening of D is A*(n₀,n₀),
whose last argument V₅ has value σK(1,1).
The second product there is a prefixed
nonstack, the third rigid, and the last
argument is attached unchanged. At A*(D,σD)
the spine is rigid from the first product.
Its last argument is rigid by the two-nonstack
calculation. Equality would identify a positive
prefix with no prefix. Thus g_ε cannot have equal
exposed children. Nor can g_ε equal J(J(v,v),v).
That would give D≈J(v,v), whereas D has
a rigid left and positively prefixed right.

No g_t equals its own square J(g_t,g_t).
For the empty string this follows above.
At a nonempty string bt, equality with the
square forces both children of g_{bt} to
equal g_{bt}. Its right child is g_t. At
b=0 this directly gives g_t≈J(g_t,g_t).
At b=1 its left child is J(g_t,g_t),
giving the same contradiction by induction.

If g_s≈g_t, the empty string cases are settled.
On two nonempty strings, right projection
and induction give identical tails. Different
leading bits would identify the common tail
value with its square, by left projection.
Thus s=t.

For a rigid argument r, projecting the left
child and using congruence give

    B_{t,k}(r) ≈ C_k(r)   iff   r ≈ g_t.

The formal comparison fails since the inert
variable cannot match a J exposure. There
are 2^{p−1−k}−1 binary strings of length
through p−2−k. Taking k=0 also exhibits an
unbounded number of inequivalent ground left
siblings at positions carrying z only on
the right. The same is true for any fixed k.

[Lean](SoleUniformCancel.lean) checks the
containment induction on lists of bits, both
occurrences, injectivity, the singleton test
and failure on z. Its root p+2 is our Z_{p+2}
opening. It assumes the local product facts
of §2, projection, congruence, symmetry,
transitivity and the exclusions for the
seed and z. Their verification on this letter
and the elementary count are ordinary arguments.

## 4. Limit of the counterexample

These are genuine subterms in the *same*
opening. They are not themselves large U
or Z labels. No lower bound on how many
questions are necessary to decide the actual
[input comparisons](2026-12-14-sole-uniform-retain.md)
follows. The pairs arise in products on
two nonstacks, which create no new high U
or Z. In particular the counterexample
does not refute a restriction to paths
retaining a source of such a label. Can
one confine all tests of arguments to
those paths? The [one-letter question](../research/questions/Q005.md)
remains open.
