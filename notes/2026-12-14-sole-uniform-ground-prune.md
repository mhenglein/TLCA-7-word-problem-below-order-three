# Replacing the ground presentation at a fixed distance from a large stack

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-advice-route.md) · ordinary proof

Use P x y=x (y x V₂ … V_d), d≥3, with
all V arbitrary. This is a ground
counterpart to [changing the unary
argument](2026-12-14-sole-uniform-prune.md).
The [next note](2026-12-14-sole-uniform-advice.md)
uses it to remove the unknown starting
index in the fixed-letter proof.

## 1. The two sets

Let h≥1 bound slot heights. Use the
[two-square products](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself)
and the [positive restriction](2026-12-14-sole-uniform-both.md#2-the-positive-restriction)
with parameters a,s. The first is
sufficiently large for the two inputs,
the second at least 4a. Allow s to
increase. This only restores equations
and relaxes the allowed syntax, preserving
both implications for the two inputs.
At a pair K(p,q) with q>0 and maximum
≥s require

    min(p,q) ≤ h   or   min(p,q) ≥ a.

Treat K(a,J) with J≥s as inert. Keep
all other equations, including all unary
equations. Write ≈ for this equality.
We may always use full equality for
a necessary observation.

Take w=h+2, δ=w+10. Put i=N+δ for a
sufficiently large N>s. The precise
requirements below are effective and
independent of any proof. Set

    F_j=K(j,0),         E_j=K(1,j).

The **small** terms T_i in the allowed
syntax use only

* F indices ≤i,
* max(p−1,q)≤i for positive pairs
  K(p,q) of minimum ≤h.

There is no other bound, in particular
none on Q or literal stacks. Mark the
2w constants E_j,F_j with i−w<j≤i.
Every unmarked rigid term in T_i that
is not inert exposes J with both children
in T_i. Indeed use the [positive table](2026-12-14-sole-uniform-both.md#3-numerical-test-for-both-columns)
with weight max(p−1,q) even if x y is
absent. At p>1 the two positive inner
successors cannot increase this weight.
Entering a small minimum from above h
can only happen at bounded maximum <s
or at a small exception, by the positive
restriction. Additional K are small
or diagonal. A diagonal of small minimum
is small. At other E and F the increase
is at most h+1 with bounded exceptions.
Q with an arbitrary right stack adds only
diagonals or small K, as do all other
unary openings.

Now use the [symbolic stack algebra](2026-12-14-sole-uniform-lift.md#1-a-symbolic-stack),
with Φ sending h_c to n_{N+c}. Use
C_B of that proof with B=2h+2, increasing
a above B if needed. Thus ordinary K,
Q and stack indices are ≤B, with no
bound on unary counts or high offsets.
Impose also these two conditions on the
symbolic syntax.

    K(l,h_c) requires l≤h,
    R_c(n_l) requires l≤h.

Call the resulting set C. Its elements
specialize to allowed terms at every
N>s. Call its members **small in C**
if they satisfy additionally

    K(l,h_c)     requires c≤δ,
    R_c(n₀)      requires c≤δ,
    R_c(n_l)     requires c≤δ+1 when l>0.

These constraints apply everywhere and
are equivalent to smallness after Φ.
There is no extra test on R_c(h_t) or
on the index of R_c on a nonstack. In
the former case both coordinates are
large. In the latter, multiplication of
the positive stack on the nonstack uses
only small or diagonal new K and preserves
every K in the nonstack, since the layers
include the stripped input. This also
explains why the two syntactic conditions
defining C suffice for allowedness.

We record a closure detail beyond
[the bound on C_B](2026-12-14-sole-uniform-lift.md#2-specialization-and-bounds).
A nonpure nonraw exposure in C has
children still in C. Decreasing an R
index also stays in C. For K(l,h_c)
at positive l−1, or in the first layer
decreasing R on a positive small stack,
the low stack at any new mixed pair is
the same positive input and is ≤h.
At a zero and a high stack it comes
from a pure right comb in a slot, hence
is ≤h. The spine at a zero right input
can add a high numerical first product
but its low stack operand at the next
product, if any, is still through h.
At two high stacks both inputs are high.
At one high stack and a nonstack the
mixed product formulas create no pair
with a low and a high stack. In particular
Q with a high index uses only a high
stack against a rigid parameter. An
ordinary unary template copies any
high syntax in a rigid parameter without
using it as a stack. The same checks
apply to all subsequent layers on rigid
values. They prove the two conditions
and the ordinary bounds simultaneously.
We can stop at any pure term of C. Its
literal syntax already satisfies both
smallness bounds.

## 2. Through the first N layers

Use L for left projection. Observe the
right child as a stack index or a star.
Recall from [the stack proof §3](2026-12-14-sole-uniform-lift.md#3-an-intermediate-range-that-cannot-be-crossed)
the long runs at K(j,t) and H_j(v).
For j large the first j−1 complete
blocks each take d choices. Block l
ends in stack index l. There is a zero
at offset d−1 and none from offset d
through d(j−1)−1. Thus two sufficiently
long runs starting within a fixed distance
on the same walk must align. The same
conclusion holds if the compulsory
zero of the later one lies in the
zero-free portion of the earlier one.

For arbitrary u rigid in C write t=Φu.
Consider a term exposing the delay

    D(–,0,N,σ^p t),       p≥0.

It has dN left choices to t. The last
first product uses operator σ^p t and
operand n_{N−1}. For p=1 it is Q with
that stack index. Otherwise it is J.
After exposure its right child is

    D(t,0,p,n_{N−1}).

No bound on p is assumed. We claim
that **none of the proper intermediate
positions**, offsets 1 through dN−1,
can equal any marked E_j or F_j. At
the initial position we make no claim.

### A possible F start

A start of a marked F at positive offset
s₀ before dN is impossible. If its zero
at s₀+d−1 is still in the zero-free
portion, this is immediate. Otherwise
the start is fewer than 2d steps before
the endpoint. Apply [the bounded delay
argument](2026-12-14-sole-uniform-lift.md#3-an-intermediate-range-that-cannot-be-crossed)
with a **negative** shift on t. For
clarity, one may increase the bound B
for this test alone to B+4. The required
stack B+5 is then on the walk after
entry into t. Before that observation
we must have met a raw term or pure K.
The former would start a long run
strictly later than the proposed one
and at bounded distance, and the latter
is excluded by the fixed K test. This
gives an effective threshold independent
of u and p.

A proposed E_j match would give an
F_j start d−1 steps later. Thus the
number q of remaining steps from that
match to t must satisfy 1≤q≤d−1.
In particular t itself reaches F_j by
d−1−q steps. At the last choice before t
the matching E right child is one of

* V_l(n₀,n_j) for l≥3,
* A*(F_j,V₂(n₀,n_j)) at l=2.

Indeed at E the initial product gives
σF_j, with Q exposure when the second
slot is a stack. The latter right child
is rigid. The former can only supply a
stack through h or a stack of index
at least j. For p=0 neither can match
the index N−1, since j≥N+11.

### The case p>0

At offset dp−1 of D(t,0,p,n_{N−1}) the
left walk reaches

    H_{N−1}(σ^{p−1}t).

This follows from the first product in
the innermost layer, as in [the raw
comparison](2026-12-14-sole-uniform-lift.md#4-comparing-two-raw-terms).
All observations in the first d(p−1)
steps are nonstacks because these layers
use two nonstacks. A zero is compulsory
d−1 steps after the displayed start.

On the opposing E side each possible
rigid right child above has a **fixed**
symbolic term with high floor j, using
h₀ there. Its left walk reaches a raw
root or a fixed ordinary K after a fixed
number of choices. Indeed follow literal
left steps, the finite paths to the
parameters at unary names and the
dl−1 choices to a raw term at K(l,h_c).
Before a raw or K, any stack observations
are fixed ordinary indices or high
indices, so the zero test is independent
of j. At raw a zero occurs no later
than d−1 steps away. For a fixed K the time to
the first zero, or its absence, can be
computed. A first coordinate ≥2 gives
a zero at d−1 at latest. At K(1,v)
with v positive one reaches F_v after
d−1 steps. From F₁ compute to the
next constant. Continued visits with
first coordinate one must repeat if
a zero is never seen.

Consequently either there is no zero,
or there is a computable constant bound
on the first zero on the opposing side.
This bounds p by the initial d(p−1)
nonstacks. If the opposing walk goes to
a fixed K, the fixed K test excludes
the H_{N−1} run, now with bounded shift.
If it goes to a raw term, its start must
align exactly with H_{N−1} by the same
bounded shifts. It has at least j−1
complete blocks.

* At p≥2 the observation of H_{N−1}
  at offset d(N−1)−1 is a nonstack.
  Indeed the operand of H has positive
  prefix. The last first product on
  n_{N−2} has Q exposure or the positive
  mixed formula. The aligned longer
  run has stack N−2 there.
* At p=1 the walk reaches t after
  d(N−1) choices from H_{N−1}. After
  another d−1−q steps it reaches F_j,
  whose compulsory zero is inside the
  zero-free portion of the longer run.
  Here j≥N+11 is more than sufficient.

This proves the claim. All constants for
the fixed K tests and alignments are
effective. For each E slot read the
fixed distances to raw or K and to the
first zero as above, bound dp using
these distances, and take the maximum
absolute displacement including the
negative shifts. Use the finite seeds
and their left derivatives through this
bound as in [the fixed K test](2026-12-14-sole-uniform-turns.md#fixed-k).
Increase N so that every proposed run
is long enough for these tests and its
zero-free part extends past d plus the
displacement bound. Also impose the
threshold of the stack lifting lemma
at B.

## 3. One-sided replacement

**Lemma.** For x in C, if Φx is ≈ equal
to any t in T_i, there is a small y in
C such that Φx ≈ Φy.

Use induction on the size of an actual
common reduct. If x is already small
in C take x. Thus ordinary stacks, high
stacks and pure terms need no step.
At prefixes strip to a smaller comparison
and restore the prefixes afterwards.

If t at rigid sort is a mark of index j,
take its literal symbolic expression

    K(1,h_{j−N})    or    R_{j−N}(n₀).

Neither imposes any condition on x.
From now on suppose t is unmarked.

At a nonraw x use the actual common
reduct as follows. A surviving constant
must be the same literal with small
specialization. A surviving unary name
gives a proper parameter subreduct.
Use induction there and restore the
symbol with its original index, including
at Q with a high index. All unary names
are allowed. At a common J reduct,
take the two corresponding children of
the actual exposures. They come from C
on the x side by literal specialization
and are in T_i on the t side. Each
comparison uses a proper subreduct.
Induction and J construction give
the result. In these uses of congruence
the stopped ground equations are not
needed. Unary openings in this restricted
system still commute with substitution
of a rigid parameter.

At R_c(v) a surviving K again forces
a small specialization. If c=0 and v
is a stack the term is already small
in C. In the remaining cases put

    b=I(0,c,v)   for c>0,      b=v   otherwise.

Thus b=σ^p u with u symbolic rigid in
C, taking p=0 at c>0. After exposure
the actual product has exactly the N
layers in §2 on Φb. For c>0 this uses
an active K with first index N+c>a
or the ordinary last U layer. Recall
that the two actual exposures of R_c(v)
and R₀(b) coincide.

When the common reduct has J root
start with that exposure. When it
retains U₀, both sides have that name.
Take its proper parameter subreduct
and start with layers 1 through N−1
on Φb. This omits the first d choices
and the opposing parameter is in T_i.
These are all remaining cases. Along
the left steps in §2 no proper position
can meet a mark. Thus every opposing
step continues through small terms. An
inert stop on that side cannot match a
J. The actual layers here are through
literal J nodes apart from a possible
final Q at p=1. If that name survives,
use its parameter subreduct for the
last step. Otherwise take the actual
left children. The result is a proper
subreduct against Φu.

Apply induction to get a small rigid u′
in C. Take

    y=R₀(σ^p u′).

This is small in C. Since Φu ≈ Φu′,
its exposure equals the original delay
up to ≈. Indeed the layers on an
opaque rigid term preserve the equality
by copying that term. No new ground rule
need be invoked in this substitution.
This proves the lemma.

## 4. Fixed symbolic questions

For each offset e with 0≤e<w put
c=δ−e>0. Ask the following two questions
in the symbolic system with **all**
ordinary equations.

* Does K(1,h_c) have a symbolic common
  reduct with an explicit J small in C?
* Does R_c(n₀) have a symbolic common
  reduct with R₀(y) for some rigid y
  small in C?

Each is uniformly semidecidable. The
second question uses the raw form because
a symbolic raw root remains raw even
though its specialization exposes J.

If a mark of index j=i−e has an explicit
J representative in T_i under ≈, its
symbolic question has a positive answer.
For E take the two actual children
against the given J and apply §3 to
obtain the symbolic J with small
children. For F take §2 through the
dN choices on the exposed delay with
b=I(0,c,n₀) rigid. The start on the
other side is the given J. Thus Φb
agrees with a small term. Apply §3
and use R₀ on the resulting rigid y.
In either case we have an equality
after Φ in the stopped system. This
implies full equality there, hence
a symbolic common reduct by [the
lifting lemma](2026-12-14-sole-uniform-lift.md#5-lifting-the-common-reduct).
This use is on C_B expressions, without
any decoding into words.

Conversely fix a finite symbolic witness
to any yes answer. For any a>B choose
s≥4a above every ordinary K coordinate
in the finite proof. In particular the
ordinary equations used there are
available. At any sufficiently large
N>s every step specializes to equality
in the positive restriction.

* Pure operations are unchanged. At
  K(l,h_t) the small first coordinate l
  stays below a. In fact all mixed pairs
  at the high marker have low coordinate
  ≤h by the closure calculation of §1.
  This holds throughout the proof. A
  reduction inside a pure subterm may
  raise ordinary indices, but cannot
  create new high syntax. More explicitly
  these reductions can only act under
  the ordinary constructors, under Q
  with high index on a rigid parameter,
  or within a raw operand of fixed
  nonstack sort. None changes an index
  or sort in a surrounding product.
* A raw step on a stack specializes
  using K of first index N+t>a. The
  exposed delay agrees on both sides
  after a raw step, by the stack
  formulas. A raw step on a nonstack
  uses just U₀ exposure. Under a raw
  name the map on a nonstack operand
  uses a fixed context on its stripped
  part and respects equality.

Thus E has the required J witness after
specialization. For F, ΦR₀(y) uses U₀
on a nonstack construction and is small.
Its ordinary opening supplies a literal
J still in T_i. The requirement on s
in this direction concerns only finitely
many pure indices and is effective given
the witness. It is independent of how
large N will be.

The symbolic questions are independent
of the inputs, positive restriction and
N. We have proved necessity for each
admissible sufficiently large choice and
sufficiency after allowing the finite
witnesses. This does not say how to
recognize a negative answer.
