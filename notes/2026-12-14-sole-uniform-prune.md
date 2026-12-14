# Replacing the argument in an arbitrary small presentation

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-pump-route.md) · ordinary argument

Use [the recognition proof](2026-12-14-sole-uniform-recognize.md)
including all its constants. The system
has a fixed finite ground restriction,
bounded stacks, K and Q, and **all** unary
equations. Take w=8(h+d+3), independent of the
ground restriction. Take i large enough
that i−w≥N+10g+10. A label of index
strictly above i−w through i is a
boundary symbol. The set T_i bounds
only U and shifted Z indices by i in
this system. Call its members small.
A representative means any term in the
same equality class. Constants include
a fresh inert rigid z when needed.

**Theorem.** For every boundary symbol
α, having a small explicit J representative
at α(r) for **any** small rigid r implies
having one at α(z). The latter implies
the same at **all** small rigid arguments
by substitution. The conclusions at z
can be taken with no additional inert
constants.

The [many cancellation exceptions](2026-12-14-sole-uniform-cancel.md)
concern arbitrary pairs of subterms.
Here the other term may be of arbitrary
size and shape, but the given side must
be a boundary symbol and we ask for the
existence of a representative. We will
construct a possibly different one at z.

All syntax and equalities before the
change of parameter may be taken without
z. Other inert constants there are kept
unchanged. If proving the general existence
assertion using another inert argument one
can also rename it or replace it by a small
rigid constant K in the resulting proof.

## 1. Keeping a path through a right delay

At an unmarked root in T_i, meaning any
root other than a boundary symbol, every
exposed child is small. At K use the fixed
ground bound in g. At Q,S no high label
is made and at U or Z use the [two-square
table](2026-12-14-sole-uniform-both.md#4-the-unary-table).
New labels have index at most w or at
most the original index plus w by
the numerical offsets, independently
of b. At Q with positive stack index
the fixed bound in g also suffices.
The S assertion holds also for arbitrary
S index since on two nonstacks no U,Z
is introduced. At an inert root there
are no steps.

Consider the following **ordinary**
right delay in the actual system.

    D(r,0,N,b),     b = σ^p Φ_r u,

where u is nonpure rigid symbolic in
O_a and 0≤p≤a. Its dN left choices lead
to Φ_r u. Every step goes through a
literal J. For the last layer its first
product is

    J(Φ_r u,D(Φ_r u,0,p,σ^{N−1}r)).

In particular p=0 gives right child
σ^{N−1}r there.

**Claim.** No position strictly before
the end of this left walk can agree with
a boundary symbol on any rigid s.

First consider a match to Z(j,s).
The left child on the delay walk is
then equal to s and leads to Φ_r u.
On the right we would need a rigid
child with σ^{j−2}s at left offset
d(j−1)−1.

* At an attachment the right operand
  is a slot on two nonstacks. Its left
  walk reaches r or the stripped next
  layer input in at most h steps if
  rigid. This follows by taking the
  operator at each application in the
  slot. The latter stripped input lies
  on the main left walk and is reached
  by continuing left from s.
* At the first product of a layer before
  the last, or of the last layer with
  p=0, the right operand is σ^l r.
  It can be rigid only at l=0.
* At the last first product with p>0
  the right operand reaches r in dp
  steps by [the nonstack
  formula](2026-12-14-sole-uniform-unary-equal.md#2-the-last-layer-of-the-delay).

All these lengths are strictly smaller
than d(j−1)−1. From a point reached
by going left from s, the demanded
observation would give a cycle through
a jump. From r it would give a jump
to a class leading left to Φ_r u.
Both are excluded by [recognition
§2](2026-12-14-sole-uniform-recognize.md#2-mixing-high-observations-with-the-projection).

For a match to U_j(s), taking d−1
left choices leads to Z(j,s). Thus
the number q of remaining choices to
Φ_r u must be at most d−1. In
particular the position lies inside
the last layer. That layer uses
σ^{N−1}r and σ^p Φ_r u. Express it
and its literal spine positions
symbolically with floor N−1. Increase
all previous high offsets by one and
use the new h₀. With two nonstacks no
ordinary level increases, so O_a is
preserved. [Recognition §4](2026-12-14-sole-uniform-recognize.md#4-recognition)
now gives s≈r.

Consequently Φ_r u reaches r in d−q
left choices, 1≤d−q<d. At the last
choice before Φ_r u the right slot
from U must agree with

    D(Φ_r u,0,p,σ^{N−1}r).

For p=0 this requires count N−1 whereas
a high U slot can have only a low count
≤h+2 or a count at least j. We next
exclude p>0.

### The last choice at positive p

Write t=Φ_r u. The displayed delay
reaches r in dp steps with last predecessor

    C_{N−1}(r,σ^{p−1}t).

Read the opposing rigid slot value on
n₀,σ^j r at the original symbolic floor
N. It is in O_a. Every high offset in
this syntax is ≥j−N. Indeed one starts
with h_{j−N}. The special high clauses
can copy its index, add prefixes, or use
it in a name, and do not decrement it.
Follow the left walk up to the indicated
predecessor. No raw image can occur
before that point since its left choice
would already reach r, contrary to the
witnessed last predecessor. Pure syntax
is also impossible up to that point by
its low observation bound. Thus each
choice specializes literally, preserving
D_B, with no decrease of the lower bound
on the high offsets. At W the first
product uses the same high offset.

By [raw recognition](2026-12-14-sole-uniform-unary-return.md#3-recognition-of-a-raw-image)
the opposing predecessor must itself be
raw. Allowing a square to open, this gives

    C_{N−1}(r,σ^{p−1}t) ≈ C_l(r,v)      with l≥j.

Compare their right delays at left
offset d(N−1)−1. The former has
J(t,D(t,0,p−1,σ^{N−2}r)) there. The
latter has a right child σ^{N−2}r.
This forces p=1 by rigidity of a
nonempty delay. After the next left
step t is reached. But the longer
delay has observation σ^{N−1}r at
offset dN−1, since l≥N+1. Reaching r
from t in fewer than d steps would
allow a high return to r. This proves
the claim.

## 2. Transport for a symbolic term

For x in O_a suppose Φ_r x has a small
representative. We prove that Φ_z x also
has one. Use induction on the size of a
common reduct W of Φ_r x and an arbitrary
small term t. We can stop as soon as Φ_z x
itself is small. This includes pure terms,
the high value h_c and the high square.
At ordinary prefixes strip to the rigid
argument, apply induction and restore the
prefixes. The argument is now at rigid
sort. If t has a boundary root, use
recognition §4 to obtain a small
representative on z immediately.

For all remaining comparisons t has an
unmarked root. If x is an ordinary J,
the common reduct is J and the two smaller
child comparisons are available from the
literal exposures. The children on the t
side are small, so use induction on both
and assemble the J. Use the same argument
on opening W_c or an ordinary U_m with
m≤2g. At W_c any surviving U is already
small on z. At the ordinary U, survival
of the name gives a smaller comparison of
the parameters, with small parameter on
the t side. In the opening case all the
new symbolic children are in O_a, since
ordinary indices in the template are ≤3g
and the old parameter is copied without
change. The opening at W_c on h_c again
creates only small ordinary levels.

At ordinary S, Q, Z or a larger ordinary
U_m we need only the parameter. If the
name survives use its proper parameter
subreduct. Otherwise take one left choice
for S,Q,Z or d left choices for U.
These reach the symbolic parameter on
the first side and use only small terms
on the opposing side, as we now check.

For U with 2g<m≤a the d−1 positions
before its Z(m,−) cannot match a boundary
Z by the short test of recognition §3.
A boundary U reached on the other side
at a **proper** position would match
Z(m,−) to one of its initial d−1
attachments, also impossible by the same
test. Two Z at the last position require
equal indices by their witnessed lengths
to the same parameter. Here again use
g≥P′ as the threshold for periodic
trajectories, since m−2>g. Equal
indices are impossible since m≤a. Thus the opposing walk uses only
unmarked steps. On the U side all the
steps before Z are through literal J.
At that Z a surviving common name
provides the parameter comparison
directly, otherwise take the exposed
left children. In either case there is
a proper subreduct for induction. After
induction restore the ordinary name,
whose index is allowed in T_i.

### Raw terms

For R_c(v), a surviving common Z gives
identical indices and the actual v=n₀,
so the result on z is small. Otherwise
the J reduct gives a proper common
subreduct for its right delay against a
small term. Write this delay as

    D(r,0,N,Φ_r b),       b=I(0,c,v).

If c>0 the value b is rigid and nonpure.
It lies in O_a. In a layer with high
first input and a stack all ordinary
levels newly made are ≤g, by the zero
and positive mixed bounds, including
at the positive left stack on a high
operand. With two nonstacks ordinary
counts only decrease or are copied.
If c=0 and v is a stack, the image on
z is already small. The mixed bounds
give new labels through N+g. For c=0
the other cases needing induction have
v=σ^p u on an ordinary prefix count
p≤a and a nonpure rigid u. Indeed
a pure operand or a high value h_l
adds no labels at this two-nonstack
product.

Thus in all cases still needing induction
write b=σ^p u as in §1. Follow the dN
left steps of the claim. Each is at a
literal J on the delay side. The opposing
steps from a small term thus continue
through small terms by the claim, and we
obtain an actual smaller common reduct
against Φ_r u. Apply induction and
restore p ordinary prefixes to get a
small representative b′ of Φ_z b. The
required new representative is

    J(z,D(z,0,N,b′)).

It is small because all its layers use
two nonstacks. It agrees with Φ_z R_c(v)
by the formula for the right delay and
the product congruence. This finishes
the induction.

## 3. Requiring a J at the root

The conclusion of §2 alone would say
nothing at a boundary root because it
is already small. Instead suppose the
given small representative is literally
J at the root. Use its two small
children.

* At U_j(r) use W_{j−N}. The two
  children of its opening are symbolic
  in O_a. Apply §2 to their comparisons
  and restore J.
* At Z(j,r) use R_{j−N}(n₀). Start
  with its exposed J and the given J.
  Since j−N>0 the right delay has a
  rigid nonpure b exactly as above.
  Apply §1 to reach Φ_r b against a
  small term. Apply §2 and restore the
  displayed J on z.

This proves the theorem. Substitution
for z is legitimate on all unary rules
because the variable is rigid. On a
small argument substitution in a small
term keeps it small. The proof uses
a **full** unary equality at an arbitrary
match. It does not bound the unary
equations required to prove the change
of argument. The [application](2026-12-14-sole-uniform-per-letter.md)
will use a finite number of existence
questions and a separate retention
argument.
