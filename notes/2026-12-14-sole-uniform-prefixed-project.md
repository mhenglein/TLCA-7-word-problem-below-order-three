# Recovering an input when the projection depends on the class

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-prefixed-inject.md) · ordinary proof, part 2

Keep the notation of part 1.
The openings of prefixed layers
have lost the earlier literal
right child. We will use the fact
that one can tell, **as a property
of a class**, which observation
is appropriate. This is never an
algorithmic test.

## 1. Projections at a ceiling

Work at a fixed ceiling, or at two
consecutive ordinary ceilings H,H+1
with a fixed separate ceiling. In
the latter case use equality at H+1
for the predicate below. Use it even
when taking the resulting classes
modulo the **old** equality at H.

Retain all P_j for 0≤j<s. Thus F
is always P₀. At a B take the two
arguments for X,Y, whether active
or inactive. At J take F for the
coordinate of f. For the coordinate
of e use these choices.

| Condition on the class of the J | Choice |
|---|---|
| No prefixed B presentation | E, the P_{s−1} of the left child |
| Prefixed B presentation, f=y | F of E |
| Prefixed B presentation, f=x | the constant 0 |

As before leave a missing choice
undefined. Each operation respects
the comparison equality. It also
respects the old equality. Indeed
on any B the property of having
a prefixed presentation agrees with
the literal shape by the injectivity
argument of part 1. Therefore whenever
a B opens, even at the higher ceiling
only, the choices on the new J give
the old arguments literally. In
the last row the y argument was 0.
Elsewhere use the ordinary projections
on the children. This proves agreement
also under forward reduction. Taking
Y=0 from a J need not give a literal
subterm. Its level is zero, and its
tree height is strictly smaller.
For all other choices we still take
proper subterms.

For an actual common reduct reached
by forward reductions, the projected
results still have a common reduct
at the projected term. The size
induction in [fixed reflection](2026-12-14-sole-uniform-layer-reflect.md#4-reflection-at-the-fixed-ceiling)
may use tree height counting endpoints
as its size. In particular reaching
0 by the new choice suffices.

Use the rank from [the repeated-slot proof](2026-12-14-sole-uniform-repeat.md#3-proof-rank).
The bounds on P_j for j<s still hold.
X and Y give strictly smaller proofs
from positive rank, with equality
of classes giving rank zero. At a B
rule both pairs are its premises.
At a J rule E uses P_{s−1} on the
smaller left proof and a further F
if needed. Constant choices on the
two sides give an identical pair.
The predicate is the same on both
sides because the proof implies
equality at H+1. No inference that
the property itself reflects from
H+1 to H is used.

## 2. Disjointness and return

Use the notation of [the list test](2026-12-14-sole-uniform-layer-reflect.md).
Now use D_l(v)=D(q,l,N,Φv) for
l=0,1,2. If b≥h, M=b+h and k=M+2,
take N≥k+5. As usual q is absent
in G and the parameter r in U.
The observations X after i choices
of Y are exactly the old ones at
i+l<N, since the actual lists are
made from B. Hence none of the three
D_l can have a T_M representative.
In U, X(D_l)=σ^l r, so D_l has
a strict size descent to r, using
stripping for l>0. In particular a
list image is excluded from T_M
in both specializations.

Here is the modified inspection of
a symbolic J at s left choices.
Recall that E first follows the
literal chain through a J. If it
reaches an intervening B after
one or more choices the remaining
depth is less than s and works as
before.

* At R(v) reached after t literal J
  nodes with 1≤t<s, take P_t first.
  In U this gives D₀(v). In G it
  gives D₁(v) for f=y or 0 for f=x,
  and E has that same result in G.
* At R(v) reached after exactly s
  nodes, E is D₀(v) in U, D₁(v)
  in G for f=y and 0 in G for f=x.
  If f=y and one further F is needed
  it advances the list by one.
* Otherwise E, where defined, gives
  a symbolic proper subterm. If one
  further F is needed and this subterm
  is R(v), it gives D₀(v) in U and
  D₁(v) in G. Every other further
  F gives a symbolic subterm when
  defined. The constant Y rule
  always returns 0.

For disjointness of any nonpure
image from T_M use the size induction
of part 2 of the layer proof. In
the case of a symbolic J against
a B in T_M, the preceding list
outcomes are excluded by the same
bound, using P_t before a possible
look into r. A symbolic proper
subterm that is nonpure is excluded
by induction. Thus X,Y have pure
representatives through b, possibly
0. Replacing both operands by those
representatives at the B opponent
still gives an opening through
M by the same height bound. This
handles the remaining case as before.

For nonreturn in U, at a J with
a B presentation any indicated D_l
gives a strict descent to r, using
P_t first if necessary. In the
absence of such an outcome both
arguments cannot have pure low
representatives by disjointness.
Continue into a nonpure projection.
A J without a B presentation still
permits actual left descent. This
proves nonreturn as before, using
strict decrease even when a choice
can be constant.

## 3. Recognizing list images

No D_l can equal the specialization
of a symbolic expression in D_b, with
the same exception as before, D₀
in G against a list image. To see
this, repeat the tests up through k.
Every opposing symbolic J which
matches a current list layer has
an **ordinary-shape** B presentation.
In fact the second argument of
every tested layer is rigid. The
new class predicate is therefore
false at that comparison, including
when the ceiling for observations
is the larger one. Thus the whole
test of [repetition §2](2026-12-14-sole-uniform-repeat.md#recognizing-d₀-and-d₁)
applies. A proper early R in U
would give D₀ at P_t. For final y
the required list there starts at
l+i+1>0. For final x its required
input has l+i prefixes, or is r
at zero. None matches. The next
test exists since l≤2 and N≥k+5.
All other cases use the original
tests for encountering R at a root,
a stack in the middle range or a
nonpure prefix on r. In particular
a list image can match only another
such image. The fixed reflection
proof now uses §1 on that pair.
At ordinary shapes and prefixed
shapes the openings specialize
literally. This proves fixed
reflection at every needed ceiling.

## 4. Can a hidden R give the extra observation?

At a non-list symbolic J with a B
presentation at the comparison ceiling,
as in [the earlier argument](2026-12-14-sole-uniform-repeat.md#using-a-b-presentation)
a proper early R is impossible in U
or in G with final y. Its P_t would
be a list equal to the specialized
symbolic F value at depth zero.
In G with final x that early R only
gives a fixed 0. Thus the second
row of the inspection in §2 can
produce an exceptional projection
on a chain of exactly s applications.

The last row poses a different risk.
Suppose f=y, there is a prefixed
B(a,0) presentation with C(a,0)=σt,
and E gives a literal specialized
R(v). The opening implies

    ΦR(v) ≈ B(t,a)                                        (3)

if the presentation is active. It
must be active since its class has
a literal J. In G, (3) is impossible.
The X observed at ΦR(v) is n₀,
whereas t is rigid. In U, F gives

    a ≈ D₀(v),

so a is rigid. Therefore V₁ must
consist entirely of y. Write it
as y^λ y, with λ≥0. Then

    t = D(–,0,λ+1,V₂(a,0)).

The equality (3) has the form

    J(r,D₀(v)) ≈ B(t,a).

The second argument of this last
layer is rigid. Taking the left
child gives

    r ≈ J^{s−1}(J(C(t,a),t),a).

For s≥2 the projection F gives a.
From a we recover r by X. This
contradicts strict descent of
minimum size.

For s=1 we have F(r)≈t. Also
P₀ of the left child in this
display gives V₂(t,a), since

    C(t,a)=J(J(a,V₁(t,a)),V₂(t,a)).

We justify the size decrease at
that child carefully. If r has a
prefixed B presentation then its
F value is 0, impossible since t
is rigid. Otherwise the choice
on r is exactly E=X, with result
V₂(t,a). Thus the displayed value
is reached by a decreasing class
projection.

If the rightmost leaf of V₂ is y,
follow right children through V₂(t,a)
to reach a. Both inputs are rigid.
If the rightmost leaf is x, start
instead at F(r)≈t. Take λ+1 choices
of Y to reach V₂(a,0), then follow
the rightmost leaf back to a.
To see that this last walk works,
each operand on that right path is
a nonstack, since the final leaf
has rigid value a. It suffices at
each step to reach the stripped
operand. With a zero operator just
strip the output. With a positive
stack strip the single prefix and
follow Y down the list. With a
nonstack operator take F and follow
Y down its list, allowing an empty
list. Strip the result as needed.
These choices never increase the
minimum size, and every actual
projection or positive stripping
decreases it. Again we have gone
from r to a and can recover r by
X(a), impossible. This excludes
(3) completely.

In particular when the extra F
is required it never introduces
a new exceptional **shape**. The
only possible **exceptional** list
output is still on a chain of exactly
s J nodes before an R. The distinction
matters. In G, D₀(v) itself is an
ordinary symbolic outcome ΦR(v).
Take s=1, f=y, V₁=V₂=y and the
opening of B(R(v),0). The extra F
gives ΦR(v) after specialization,
with no R on the left chain.

## 5. Reusing the rank and cutoff proof

At a B proof on two non-list symbolic
sides take X,Y using the predicate at
H+1. Each side has its actual B
presentation modulo H, so §1 recovers
the two old operand classes. As in
the repeated proof, a nonexceptional
outcome is symbolic through the same
bounds, possibly the fixed 0. The old
identity used for restoration therefore
holds before invoking fixed reflection.
At an exceptional outcome the two
sides must have the same shape of s
applications above R. Indeed an
exceptional list cannot match a
symbolic outcome by §3. The two exceptional lists have
the **same starting index**. In G
with final y this is 1, in U it is
0, with one added at a required extra
F. That last choice depends on the
same class at H+1. In particular
we can recover the operands of both
R by the same remaining Y choices.
For final x a fixed 0 may instead
make both results nonexceptional.
The full calculation uses no bound
on an ambient parameter.

This proves the transfer of
[repetition §3](2026-12-14-sole-uniform-repeat.md#3-proof-rank).
The cost s+1 still suffices for
the exceptional pair since all the
P_j for j<s give the literal inputs
of the s applications. The R operand
still has at most the premise rank.
A J proof always uses its actual
two smaller proofs.

For [the cut](2026-12-14-sole-uniform-repeat.md#4-the-same-four-types-of-mark)
use the same proof. At a symbolic
mark against the other side the high
argument cannot be recovered by the
constant rule or by an exceptional
list, which is rigid. It still has
to be the corresponding special
symbol. This also covers a prefixed
mark. For a small representation under
a B proof every chosen slot still
gives a small representation since
0 has level zero. In the exceptional
case the extra choice has merely
shortened the remaining list by one.
The proof needing a literal J for
a mark uses the actual symbolic
opening. In the prefixed case the
term B(t,e) there is literal, and
the additive level bound and bound
through h on ordinary levels in that
special opening continue to hold.
Thus the same induction gives a
single cut. The bound N≥b+h+8 of
the earlier argument accommodates
N≥k+5 here and also one lowering.

Finally C e has rigid result even
when C is prefixed, so the remaining
slots attach by literal J. At a
compiled layer with nonstack second
argument the first product still
has the required direct left path.
Thus the [finite translation](2026-12-14-sole-uniform-layer-finite.md)
is unaltered. This proves the
[extended decision](2026-12-14-sole-uniform-prefixed.md).
