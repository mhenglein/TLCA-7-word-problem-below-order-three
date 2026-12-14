# A match inside the test forces two strict decreases

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [prefix paths](2026-12-14-sole-uniform-final-y-prefix.md) · ordinary proof, part 4

Use part 3, and write P_l for
the test (1) there. Use g as
in its §3, and set

    a=6g,   B=10g,   k=20g,
    l=2k+2h+5,   q(i)=h(i+2),
    T=4(k+l+q(l)+h+10),   M=4T,   N≥100M.

Take the ordinary collapsed system
of [the original proof](2026-12-14-sole-uniform-spaced-unary-return.md).
All actions considered are exposed
there. An action of level n on
s has left child s and right
child D(s,0,n,v) for some v.
This includes a raw image on r
with n≥N. No bound on either
parameter is assumed.

## 1. Inside the slot

Suppose m≥T. On P_k in an
action of level m on s consider
any rigid position starting
**after** the F into V_t.
Include the root of the slot.
This position cannot agree
with an action of level n≥N
on r.

Suppose otherwise. The rest of
the test has through ρ left
choices and length through q(k).
If its next step is L it enters
r. If F it enters the right
delay of the new action. Part 3
§1 forces a visit to r before
observing σ^k s, since n>q(k).
The suffix from r is a jump.
In particular

    size(s) < size(r).                                     (1)

Let u denote the common right
child at the proposed match.
It is rigid. By part 3 §2 it
reaches s or z, the rigid second
input of block k, by C≤dk+h
left choices. But u is also the
right delay of the action on r.
At position

    b = dl+d−t > dk+h

along its left walk, P_l
continues by F and the path in
the slot, giving σ^l r.

If the walk reached s this
gives a jump from s back to r.
Otherwise it reached z, the
start of block k+1 in the
original delay. At b−C further
left steps the position there
is in a block i with

    k+1 ≤ i ≤ k+1+l.

Indeed b<d(l+1). There are
more than q(l) further layers
after that block since m≥T.
An F at **any** such position
enters a slot evaluated on
σ^i s and a rigid second input.
This is true at the first
product too. The continuation
of P_l in the slot has at
most ρ left choices and length
at most q(l). By part 3 §1
it can only see σ^i s or pass
through s. In the former case
r=s by stripping equal counts.
In the latter case s has a
jump to r. Each alternative
contradicts (1). This proves
the exclusion.

If r=s, the proof already
ends at (1). In that case
m≥k+2 suffices. The last
claim still requires n≥N.

## 2. Before the slot

The [opposing jumps](2026-12-14-sole-uniform-spaced-unary-read.md#1-two-opposing-jumps)
still exclude a raw image of
level n≥N at any position on
the left walk from the first
F in P_k through the position
of the next F. Here m≥k+4
suffices. Indeed the common
right child is rigid. It is
a slot on a prefixed s and
the current rigid second
input z′, so reaches s or
z′ within h left choices.
The raw test P_{n−2} starts
its slot later, yielding a
jump from s or z′ to r.
But the raw left child r
leads left to z′ and still
has the observation P_{k+2}
ahead on the original delay,
giving a jump to s. Include
the initial left choices in
the jump in the z′ case.
Both contradictions use only
part 3 §3.

Consequently a nonraw rigid
image of an expression in
O_{a+2g} cannot match an
action of level m≥T. From
the right child of the
symbolic expression follow
P_k. Sections 1–2 exclude
a raw throughout. The symbolic
path therefore specializes
literally. The final count k
is above the bound a+5g by
part 3 §3 and below N.
Neither an ordinary prefix
nor a special h_c can supply
it. The argument uses only
paths which exist in the
image. At W use its actual
ordinary U opening. In a
ceiling comparison where
the action exposes, a rigid
image in O_{a+2g} meeting
it must thus be raw. Its
left child at that ceiling
recovers r.

## 3. The same parameter

For clarity the corresponding
exclusion in D_B is only needed
on the same parameter. Use
[nonreturn §4](2026-12-14-sole-uniform-spaced-unary-return.md#4-recognizing-an-action-on-r)
once §§2–3 there have been
established. Keep m≥k+4 and
take s=r. At the symbolic
J with pure left child and
nonpure right child the test
P_k cannot enter pure syntax,
by part 3 §3. A raw in the
test is excluded by §§1–2
here.
A W can simply be followed
symbolically. Its exposure
preserves D_B. An F at one
of its proper residuals need
not give a high prefix, but
no such requirement is used.
If a raw is reached later it
is excluded at that position.
All remaining steps therefore
specialize literally. The
final count k must be on a
nonpure argument matching r,
contrary to nonreturn. This
proves the required exclusion.
