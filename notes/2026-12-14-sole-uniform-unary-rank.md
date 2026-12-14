# Moving a proof to the separate ceiling without raising its rank

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-unary-pump-route.md) · ordinary proof, second part

Use [part one](2026-12-14-sole-uniform-passive.md)
throughout, including its bounds.
The ambient system can be A or any
B(ℓ). Compare two ordinary ceilings

    ≡  at H,      ≈  at H+1.

The extra ceiling ℓ in the ambient
system, when present, does not change.
We work on classes for ≡. Exposure,
stripping and taking raw children
are defined at the larger ceiling,
with results still taken modulo ≡.
At U and Z newly active this is
well-defined since a formerly free
unary name identifies the parameter
up to ≡. The template preserves ≡.
At names still free we may take the
parameter directly when specified
below. This is not a J exposure.

## 1. Proofs

Use these rules on pairs of classes.

1. Identical classes, rank zero.
2. Two J exposures with proofs of the
   child pairs. Two equal positive
   ordinary prefix counts with a proof
   on the stripped pair. Two ambient
   raw roots with operands, with a
   proof on their children as defined
   in part one. In each case take
   rank one plus the maximum child rank.
3. The same ordinary unary context f
   on two parameters, with a proof
   on the parameters. Allow a unary
   name, also an inactive one. For
   an active U at H+1 allow any of
   its residuals along the left spine
   before reaching the parameter.
   Use the same literal choice of f
   on both sides. The rank is the
   parameter rank plus the length q
   of this path to the parameter.
   Use q=1 at Q,S,Z or an inactive
   U, q=d at an active U, and the
   remaining length at a residual.
   The direct free-name step is used
   only at an inactive U or Z.

Any proof implies ≈, by congruence
and the openings. In A every ≈ has
a proof by induction on an actual
common reduct, as in [the ground
proof §2](2026-12-14-sole-uniform-ground-pump.md#2-proofs-on-classes).
A surviving ordinary name uses rule
3. In B(ℓ) we require **no** converse.
In particular we do not need to turn
a surviving R_c with a proof on its
operand into a proof on the two I
expressions of comparable size.

From distinct classes one left step
at J exposures gives a strictly smaller
proof. At rule 3 keep the shorter
residual or take the parameter proof.
For this rule equality of left-child
classes implies equality of the starting
classes, since the remaining choices
reach the parameters modulo ≡. This
applies even if one choice uses an
opening newly active at H+1. Thus any
positive number of available left
choices from distinct classes leaves
a strictly smaller proof, using rank
zero after any equality of classes.
At a free ordinary name use its direct
parameter comparison. At a passive raw
pair of distinct classes only rule 2
can apply. The extra raw child has a
strictly smaller proof.

## 2. An ordinary name on a symbolic argument

Write Φ=Φ_r. We need to deal with
a presentation as f(v) which holds
only as an equality of classes. We
give two tests. All necessary observations
can be made after the collapse of
part one §2, in full ordinary equality.
We keep the notation r there also
for its image. Left paths in symbolic
expressions below are ordinary
exposures, except when the direct
free-name step is explicitly taken.

### A large ordinary name on a pure argument

Suppose x is nonpure rigid in D_B
and Φx agrees with f(v), with f a
context having a path of q left
choices to v. Assume no symbolic raw
term is met at the first q positions
of this walk, i.e. before the parameter.
Require **J exposures throughout** at
H+1. No direct free-name step is
allowed in this test. For example a
free U image of W on a low r would
give a low endpoint by such a step.
Then its endpoint is the image of a
**nonpure** symbolic expression in D_B.

Follow the symbolic choices. Each
ordinary nonpure nonraw exposure stays
in D_B, as does a W opening, by [the
pure-subterm bound](2026-12-14-sole-uniform-unary-lift.md#3-a-bound-on-pure-subterms).
If the walk reaches a pure term,
then v has a representative in E_{B+g}
by the ordinary left bound. We exclude
this possibility. Write m for the
ordinary index of f (zero for Q, and
the original U index at a residual).
If m≤k+2, the template or residual
on that low representative lies in
E_M by the opening bound. This would
contradict [disjointness](2026-12-14-sole-uniform-unary-return.md#1-disjointness-from-bounded-terms).

Let m>k+2. At the last position before
the parameter we have a Z(m,v) or
S_m(v) presentation. The first case
includes the end of the U spine.
The symbolic position cannot be pure,
since a pure position earlier would
give the test at count k from E_B
within at most two right choices.
It is not raw by assumption. Expose
it and take the right child. This
symbolic child is still in D_B and
matches the ordinary right delay

    D(v,0,m,n₀)   or   D(v,0,m,σ^m v).

After d(k+1)−1 left choices the right
observation is σ^k v, since all the
layers through k have rigid second
input. We check that no symbolic raw
image can occur on this left walk
through the test position.

Indeed the opposing positions are all
in layers with two nonstack inputs,
the second rigid. At a first product
the right child is σ^l v. At a slot
attachment a rigid right child reaches
v or the next layer input in at most
h left choices, by following stripped
operators. The next layer input is
reached also from the left child of
the attachment by continuing left.
If the opposing position were a raw
image, its left child would be r and
the rigid right child would supply
σ^{N−2}r after d(N−1)−1 left choices.
Reaching v early is impossible by
its E_{B+g} representative. Reaching
a point on the left walk from r
early would give a forbidden high
return to r. This covers the first
product too, where the right child
can be rigid only at l=0.

Thus one can follow symbolic exposures
to the test. A pure position encountered
there could give at most B+5g. The final
count k is less than N and greater
than B+5g. The symbolic result must
therefore have k ordinary prefixes on
a nonpure term, giving v up to equality.
This contradicts disjointness from
E_{B+g}. It proves the assertion.

### With bounded ordinary levels

Now start with x in O_a, nonpure.
Suppose as above that Φx is presented
by f(v), without a raw position before
the parameter. The ordinary left walk
through q≤d gives an endpoint x_q in
O_{a+g}, nonpure by the first test.
Then

    m ≤ M+5g+2.

Otherwise use the Z or S test at
m−2 at the last position, on its
symbolic right child. The last
position is nonpure and not raw, and
that child lies in O_{a+2g}. The
[observation lemma](2026-12-14-sole-uniform-recognize.md#3-two-short-tests)
says that such a high observation
after left choices is directly on r
or already on the left walk from r.
The former would give a return
r=Φx_q. The latter would give a jump
from r to Φx_q of count >M+5g,
forbidden by [recognition §2](2026-12-14-sole-uniform-recognize.md#2-mixing-high-observations-with-the-projection).
Here we use that Φx_q itself leads
left to a nonpure image in zero
steps. This proves the bound.

### If a raw position intervenes

The short slot test excludes any raw
image opposite the first q−1 positions
of a U spine with q choices remaining,
including a residual. Thus a raw
position can occur only at the last
position **before** reaching the
parameter. The last choice then gives
r. Suppose f is active through its
whole path at H. We claim

    m ≥ N−1.

At that position a J with right stack
zero cannot match the rigid right
child of a raw. At Q_t(r) the opposing
right A*(r,n_t) reaches r in bounded
length, since t≤b. For t>0 take d−1
choices to H_t(r) and dt more. At
zero the initial product n₀ · r=σr
gives r as stripped operator of the
second product, with d−1 choices in
all. A later high observation on r
would give a forbidden return.
At Z(m,r) the right delay reaches r
in dm−1 choices. At S_m(r) it takes
dm choices, by the nonstack formula.
If m≤N−2 either arrival precedes the
compulsory observation σ^{N−2}r at
d(N−1)−1 on the raw right delay.
This is again a forbidden return.
Take N large also for the finite
Q bound. It follows that f in this
case is a large S, Z or U context,
with the asserted index.

## 3. The rank comparison

Let the two classes be Φx and Φy
with x,y in D_B. Suppose there is a
proof of rank n in the ambient system.
Then there is a proof of rank at most n
on x and y in

    B(H+1−N),    still with ordinary ceilings H,H+1.     (R)

The system on the right replaces any
previous extra symbols. We do not carry
the syntax of r into it. The statement
also allows two arbitrary pure terms,
and holds with G in place of g.

Use induction on n. At equal classes
apply [fixed-ceiling reflection](2026-12-14-sole-uniform-passive.md#3-reflection-at-a-fixed-ordinary-ceiling)
and increase the separate ceiling by
one. At two pure terms use their
unchanged equality at H. We may
therefore assume distinct classes.

**Two pure terms at arbitrary levels.**
Use the same last rule. A node has
ordinary children since exposure of
a pure term at H+1 gives only pure
terms. A passive raw is impossible.
At a common f use the actual pure
representatives at the ends of the
q choices or the free-name step.
These are equal modulo H to the
parameters in that proof, because
all those projections act on classes.
The original identities at H with
f on these representatives still
hold in the target. Indeed H equality
between pure terms uses only ordinary
forward reductions. Apply induction
to the parameter proof and restore
the **same** context. This preserves
the rank bound.

Otherwise both sides are nonpure
by disjointness. Prefix pairs use
their common count and induction.
A high value could match only the
same high value. At a nonraw rigid
pair under rule 2 use the same
exposures. Though the original terms
are ordinary specializations, their
nonraw exposures have symbolic children
in D_B specializing literally. An
active W image has index N+c≤H+1,
so its symbolic W is active under
the new separate ceiling. Every
ordinary U or Z with index H+1
is still available at the larger
ordinary ceiling in the target.
The two smaller proofs yield the
node as required.

**A surviving ordinary context.** At
an inactive ordinary U,Z above H+1,
use the parameter proof and restore
that free name. Indeed the original
terms must have exactly that root.
A W or raw image with such a free
name would require the same symbolic
image on both sides, by nonreturn
and the pure bound as in part one §3.
This would give equal classes.

At rule 3 with active path both sides
can be followed symbolically until a
raw term, the parameter or a pure
position. A pure position reached
strictly before or at the parameter
would give v represented in E_{B+g}
on that side. The first test of §2
excludes this in the absence of a raw
term. Here after entry into pure
syntax there is no later symbolic raw.
If a raw term occurs it must be at
the last position before the parameter.
The opposing position is also raw
by the raw exclusion. It cannot have
been reached through pure syntax
since a low representative could
not supply that test. Thus both
parameters are r modulo ≡. Rule 3
would give identical starting classes.

In the remaining case obtain nonpure
symbolic endpoints x_q,y_q in D_B.
The old identities

    Φx ≡ f(Φx_q),        Φy ≡ f(Φy_q)

hold since the paths are defined on
classes. Both right expressions inside
Φ lie in D_B. This is why the nonpure
endpoint matters. The levels of f
may be arbitrarily high, but all
new levels above g in its template
are directly on the nonpure parameter.
By fixed-ceiling reflection and the
increase of the separate ceiling the
identities hold on x,y at H in the
target. Apply induction on the smaller
parameter proof and restore f there,
adding precisely q. This works even
at a U or Z free at H and active
only at H+1.

**Raw case.** In the presence of a raw
term both terms are raw, by the raw
exclusion, and rule 3 has already been
handled. An inactive Z above H+1
could not compare with a distinct raw
class on this same r. We have a node
with a proof of strictly smaller rank
on the right delays. At the separate
ceiling H+1−N both symbolic roots have
raw children. As in part one §3 call
them b,b′. Equal stacks or equal high
values give identical classes under
the extra raw constructor. Otherwise
we have two ordinary prefix counts p
on symbolic rigid u,u′. Use the dN
left steps in the two right delays
to reach Φu,Φu′, all through literal J.
The resulting rank is at most the rank
on the right delays, and strictly less
than that rank when the right classes
differ. In the latter case apply
induction and restore the positive
prefixes in **one** step if p>0.
If the right classes agree, Φu ≡ Φu′
and part one gives equality of u,u′
at H in the target. This gives equality
under the prefixes at rank zero.
Thus in either case we have a proof
on b,b′ of rank at most that on the
right delays. One raw-child step now
suffices. This proves (R).

The ability to leave the **ordinary**
ceiling at H+1 in (R) is essential.
The [next step](2026-12-14-sole-uniform-unary-move.md)
will use a smaller-rank retention
hypothesis to remove it at ordinary
small terms in the target.
