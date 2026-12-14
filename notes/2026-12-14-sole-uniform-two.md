# Uniform decision for the whole first-slot-x family

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-two-route.md) · ordinary proof

**Theorem.** Given any letter

    P x y=x (y x V₂ … V_d),    d≥1,

where the V are arbitrary nonempty
application trees on x,y, and two
finite nonempty trees over P alone,
unrestricted untyped βη conversion
of the translations is decidable.
Both words may diverge. The decision
requires no test of the relative
growth of the two bounds.

Use [C119](../research/claims/C119.md)
at d=1 and d=2,V₂=x and
[C122](../research/claims/C122.md)
at d=2,V₂=y. Use [the uniform
decision for d≥3](2026-12-14-sole-uniform-decision.md)
at every longer list. It remains to
justify d=2 with V=V₂ a nonleaf.
Use the [two-slot ground argument](2026-12-14-sole-uniform-two-ground.md)
for the ground cut. We now verify
the changes needed for the unary cut.

## 1. No loss of a block in the unary delays

Use the same [ordinary products](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself)
as on the ground, now with K already
restricted. Each ordinary ground rule
has fixed level bounded in g₀, including
the separate D₀ opening if active.
The level of every such rule can be
read from its finite body. Include the
exceptional double prefix in computing
these bounds.

In the [symbolic nonstack syntax](2026-12-14-sole-uniform-unary-lift.md#1-a-high-nonstack)
h_c now means σ^{N+c}r. The operators
of the layers in D(r,0,m,v) are
**nonstacks** σ^l r. The first inputs
in I are also nonstacks. Each of
these layers gives a rigid result
by the mixed case of the [two-slot
calculation](2026-12-14-sole-uniform-two-ground.md#1-the-exceptional-layer).
This also holds symbolically. In the
high-zero case the first product is
h_{c+1} and the second has rigid
root R_{c+1}, with no outer prefix.
The layers in H on a nonstack also
have a nonstack input. Thus the only
shortened run on the ground does
not occur in any of these delays.

The product, level and observation
bounds of [unary reflection §§3–4](2026-12-14-sole-uniform-unary-lift.md#3-a-bound-on-pure-subterms)
follow with the same proofs, with
these details.

* An exceptional double prefix from
  n₁ on n₀ has bounded count and the
  fixed ground D₀ as stripped part.
  Further zero prefixes in a slot
  add at most h. It cannot produce
  a new large level above g except
  on the original opaque argument,
  by the same mixed induction. At two
  positive stack assignments it cannot
  occur. On a zero and a nonstack the
  ordinary stack entries are the low
  zero combs, as before.
* At ordinary U the opening is
  J on the first product and the
  one slot. Its path to the parameter
  has length two. For an ordinary
  unary Q,Z,S the opening has J root
  with the parameter as left child.
  The right delay is rigid. New large
  ordinary labels in U or Z still
  obey [the unary table](2026-12-14-sole-uniform-both.md#4-the-unary-table).
  All constant allowances can be
  increased effectively before N.
* The test from C_m or S_m has
  directions Rt, then 2(k+1)−1 left
  steps, then Rt for k≤m−2. Every
  layer through k uses a rigid second
  input. The two choices in such
  a layer are literal J choices.
  Its first product has right child
  σ^k r. A U requires just one earlier
  left step to the Z. In particular
  these tests use no deleted last
  observation.

Consequently the [disjointness, guard
and nonreturn proofs](2026-12-14-sole-uniform-unary-return.md)
still apply. In their spine arguments
there is just one attachment before
the first product. The possible
surviving Z there supplies its own
parameter comparison. The projection
can deviate at that one attachment
or at the first product. The proofs
use no positive lower bound on the
number of intervening attachments.

## 2. The last predecessors

We check [the last-layer argument](2026-12-14-sole-uniform-unary-equal.md#2-the-last-layer-of-the-delay)
explicitly. Put a=σ^{N−1}r and follow
the right delay to distance 2N−2.
This is the last layer A*(a,v)
itself. After one more left step
the positions are

| v | Position at 2N−1 | Reason |
|---|---|---|
| n₀ | r | The entire last layer is C_N(r,V*(a,n₀)). |
| n_t, t>0 | H_t(a) | The operator of the last product is σH_t(a). |
| σ^p u | J(u,D(u,0,p,a)) | It is the literal first product on two nonstacks. |

In the last line the layer at 2N−2
is J on that first product and the
slot. Thus the [short-child conflict](2026-12-14-sole-uniform-unary-equal.md#3-a-short-right-child)
with the first line uses the layer
itself. The parameters are still
obtained by literal descent at two
nonstack entries. In the second line
2t more steps reach r with predecessor
C_{N−1}(r,n_{t−1}). At t=1 this
is the first product in U_{N−1}(r).
For a positive p in the third line
the right child takes 2p steps to r
with predecessor C_{N−1}(r,σ^{p−1}u).
The witnessed lengths distinguish
the counts as before.

For the remaining comparison between
the second and third lines, the
predecessor from u is at 2t−2.
This can be zero. Then the required
raw recognition applies directly to
u without intermediate choices.
In the comparison of its right
delay with the longer one, at offset
2(N−1)−1 we have the same three cases
as in [the positive-stack argument](2026-12-14-sole-uniform-unary-equal.md#4-positive-stack-against-nonstack).
At t≥3 the observation in the shorter
delay comes from U₀ and is low, while
the longer gives count N−2. At t=1
the shorter gives r, excluding the high
return. At t=2 it gives H₁(σ^{N−2}r),
with arrival at r at 2N−1 preceded
by Z(N−2,r). For a longer index >N
the high observation there excludes
the match. At index N the stack
positive case has the later witnessed
arrival. Against zero use
2(N−2)−1 < 2(N−1)−1 in the right
delay of the predecessor. Against a
nonstack use the short-child conflict
at 2N−2. These arguments use only
strict inequalities valid at length
two.

## 3. Recognition, shorter paths and ceilings

For [recognition](2026-12-14-sole-uniform-recognize.md)
the single early attachment has the
same short slot bound h(1+2h).
The forbidden return by left choices
and one high right choice uses the
same proper subterm proof. A high
Z or S cannot match this attachment,
since its required high observation
comes later than the short arrival
at the parameter or a ground
constant. Two boundary labels are
therefore distinguished by the same
tests, with the path lengths to the
argument now one or two.

In [the right-delay exclusion](2026-12-14-sole-uniform-prune.md#1-keeping-a-path-through-a-right-delay)
the only late possibility at U is
q=1 remaining choice. The endpoint
then reaches r in **one** step. At
zero p the required count N−1 is
still excluded. At p>0 the opposing
predecessor of the last right delay
is at 2p−1, and the comparison of
the two raw predecessors gives p=1
by the same final count test. In
that case the shorter reaches the
endpoint at 2(N−1), then r after
one more choice. This is **exactly**
the position 2N−1 with the high
right observation in the longer
delay. A zero-length left walk
before the high return is forbidden
as well. This proves the required
strict exclusion.

With these verifications the three
parts of the unary cut apply as
follows.

* [Separate ceiling](2026-12-14-sole-uniform-passive.md).
  The extra raw child is rigid after
  at least one layer, and its symbolic
  formation respects smallness by
  §1. W gives a J with the raw first
  product on the left and one slot on
  the right. All appearances of an
  opening with a possibly surviving
  name are covered by §§1–2.
* [Rank transfer](2026-12-14-sole-uniform-unary-rank.md).
  In the nonpure endpoint test the
  high observation uses the initial
  layers on rigid nonstacks. Each
  right slot has the short path by
  following operators. At Q_t(r)
  the right walk reaches r in 2t+1
  steps at t>0 and one at t=0.
  The same comparisons at S and Z
  use 2m and 2m−1, both strictly less
  than 2(N−1)−1 when m≤N−2.
  The proof rank needed for the
  raw comparison uses 2N available
  choices, in particular at least one.
* [Moving the presentation](2026-12-14-sole-uniform-unary-move.md).
  There is at most one interior
  position at a surviving context.
  For U this is J on the parameter
  and zero, Q₀ or Z. A residual
  consisting of the last Z alone
  at index H+1 cannot agree at H
  with a small explicit J. In the
  remaining cases the same interior
  mark and raw tests of §3 above
  apply. The simultaneous induction
  and interval selection need no
  further length hypothesis.

This gives the finite unary ceiling.
Apply the same [finite comparison](2026-12-14-sole-uniform-spines.md)
and [C121](../research/claims/C121.md)
as in the decision for longer lists.
This completes the ordinary proof.

## Limit

No unrestricted decision or
undecidability follows for a general
one-letter body. The [general
problem](../research/questions/Q005.md)
remains **open**. Can the first
argument after y be an arbitrary
tree? Even taking it to be y changes
the first product of a layer on two
nonstacks and removes an observation
of the first input used in the proof.
