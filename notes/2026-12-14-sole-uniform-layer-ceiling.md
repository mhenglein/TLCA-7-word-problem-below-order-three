# Moving a proof between two ceilings

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-layer-values.md) · [part 2](2026-12-14-sole-uniform-layer-reflect.md) · ordinary argument, part 3

In the ordinary system or either
separate system, write

    ≡    for the ordinary ceiling H,
    ≈    for H+1.

The separate ceiling, if present,
does not change. Use H≥N with the
bounds of part 2.

## 1. Rank

Use finite proofs on **classes for ≡**.
The terms in a judgment can be any
representatives of those classes.
The rules are symmetric.

* Equal classes have a proof of rank zero.
* At two J exposures available at H+1
  use proofs on both pairs of children.
* At two B presentations of the classes
  use proofs on both pairs of arguments,
  whether or not the B roots are active.
* At equal positive ordinary prefix counts
  use a proof on the stripped terms. At
  two ambient R roots use a proof on
  the operands.

Each noninitial rule adds one to the
largest premise rank. At a newly available
B exposure the children as classes for
≡ are well defined. The old root was
inactive, so its operands are determined
up to ≡. Formula (1) preserves ≡.

These rules prove precisely ≈.
Soundness uses congruence. For completeness
induct on a finite common reduct. At
a common J use the two exposed pairs,
at a surviving B, prefix or R use its
argument comparisons, and at a remaining
constant or special value use identity.

From any such proof, F,E where defined
have proofs of rank at most one less,
floored at zero. In the J rule use the
right pair for F and F of the left pair
for E. The B rule has both required
proofs as premises. Equality of classes
gives equality after the choice. Ordinary
stripping has the same property. Thus
m such choices reduce the bound from
n to max(0,n−m). This assertion need
not hold for L.

## 2. Rank under the separate ceiling

Fix G or U and write Φ for the map
into the ambient system at N. Given
a proof of rank n on Φs,Φt for
s,t in D_b, there is a proof on
s,t of rank **at most n**, in the
corresponding separate system with

    ℓ = H+1−N.

Both its ordinary ceilings still have
the values H,H+1. This is a new system
even if the ambient system was itself
separate. Its special letters stand for
the one specialization being considered.

Induct on n. For equal classes apply
[part 2 (2)](2026-12-14-sole-uniform-layer-reflect.md#4-reflection-at-the-fixed-ceiling)
at H and then increase ℓ by one.
This covers n=0. Two pure sides have
the same proof in ordinary syntax.
Indeed every rule in such a proof
stays ordinary, including the choice
of presentations within old classes.
Openings preserve presence and absence
of ambient special symbols by the
literal argument occurrences in (1).
Two ordinary terms equal in the
ambient system use only ordinary
reductions to their common reduct.

In the remaining cases apply the
exclusions of part 2 at H+1. Both
sides are nonpure. Special values
require the same offset, and at
ordinary prefixes use induction on
the stripped pair. At two list images
take the positive number of choices
to the operands from part 2 §3.
Use induction and the R rule.

If either non-list side has an
exceptional E, both are J(R(v),w)
with respective operands. Use F for
the w pair, and E followed by the
specified Y choices for the v pair.
The latter uses at least two choices.
For n≥2 the rank through R is
therefore at most n−1 after induction.
For n=1 the v pair is equal in old
classes after transfer, and congruence
gives rank zero already at R.
Thus the final J rule fits the
required rank.

It remains to treat non-list ordinary
rigid expressions without exceptional E.

* In the J rule expose both actual
  symbolic roots. A needed special
  activation satisfies c≤H+1−N,
  so these steps are available.
  The children specialize literally
  and stay in D_b. Use induction
  on the two premises.
* In the B rule the symbolic sides
  need not themselves be B. Nevertheless
  each has X and Y given by symbolic
  expressions x,y in D_b, including
  the possible constant n₀ in the
  table of part 2. Use the actual
  B presentation at the old ceiling.
  It says for the first side

      Φs ≡ B(Φx,Φy).

  The term B(x,y) also belongs to D_b.
  Apply (2) at H, then increase ℓ
  as above. This gives s ≡ B(x,y)
  in the target separate system.
  Treat the other side in the same
  way. The X,Y pairs have smaller
  proofs. Apply induction there and
  use the B rule in the target.

This proves the rank assertion.
It is important here that we never
need to use a special symbol for a
proper suffix of a list. For example
in G the list image itself could be
a B with such a suffix as second
argument. Transfer of the B presentation
is used only after excluding the list
and exceptional cases.

## 3. The four boundary questions

Set

    b=h+2,    w=h+2,    δ=w+2,    i=N+δ≤H.

Choose N large enough for part 2
at b, also when decreased by one.
We can for instance use N≥b+h+8.
For each of the four types of mark
in part 1 and each offset 0≤i−j<w
ask the following question **in the
ordinary system**. In U use the
same inert z for every test.

    Does the mark have a literal J
    representative in T_i modulo ≡?

Let S(i,H) be the successful types
and offsets. They refer to no ambient
separate system. A yes answer remains
valid after substituting any small
rigid term for z, also in a separate
system. Reduction of a context on a
rigid argument uses no test of that
argument's internal syntax. A term
of T_i is called small. A small
representative will always be for ≡.

At a fixed H, we will prove

    S(i,H) ⊆ S(i−1,H),                                 (3)

and, if the reverse inclusion holds,

    small terms equal at H+1 are equal at H.             (4)

Both proofs use the same transfer.
Write Φ′ for specialization at N−1
into the ordinary system, on z for U.
Thus a mark on r, written symbolically
using h_{j−N}, shifts to the corresponding
mark of index j−1 on z. In particular

    (N−1)+(H+1−N)=H.

See [part 4](2026-12-14-sole-uniform-layer-retain.md)
for both inclusions and the ceiling.
