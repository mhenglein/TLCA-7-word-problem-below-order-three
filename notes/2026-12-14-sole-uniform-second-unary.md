# The unary match cannot end in the outer layers

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 3](2026-12-14-sole-uniform-second-origin.md) · ordinary proof, part 4

Use part 3 with d≥3, V₁≠x,
V₂=x. Take r=2h+10 and

    min(m,f)>4B(2r+3).

Let P=X_m=R_m and Q=Y_f=Z_f in
the unary pass. For every rigid
parameter u,

    P(u) ≉ Q(u),
    P(u) ≉ L^t R Q(u)       for 0≤t≤df.                     (1)

The notation on the right means
take R first and then t left
choices. We also exclude

    L^t P(u) ≈ Q(u)        for t>0, t≠d−1                     (2)

when the choices are defined.
In necessary comparisons coming
from the suffix rule, the parameters
agree by the free D endpoint on
the two direct paths. Thus these
tests apply without an assumption
on the original input parameters.

## 1. The first action

Write

    T = V₁(n₀,σ^m u),        W = σ^m u acting on T,
    V = V₁(σ^f u,n₀),        w = A*(σ^f u,n₀).

Use designated squares as usual.
The value W is rigid with left
child u, and

    L^{d−2} P(u)=J(W,n₀),      L^d P(u)=u.

The only possible obstacle to
the left child of W in a mixed
product would be a high C on n₀.
But V₁≠x cannot give n₀ on the
first assignment. All other needed
C are active.

At any 1≤i≤d−1 we cannot have
L^i P(u) ≈ u. Indeed this
descendant still sees W and
therefore observes u with count
at least m−2 by part 3 §2, in
contradiction to part 3 §1.
Equality of P(u) and Q(u) would
give this at i=1. A match in
(2) at t<d−1 gives it at i=t+1.
For t≥d a descendant of u on
the left path would be Q(u),
which again reveals u by the
high operator test. At t=d−1
one has to compare W and Q(u).
For the application below only
a direct word from P continuing
at that position matters. Its
possible continuation inside W
requires separate treatment there.

## 2. Inside Q

After R on Q(u) and df left
choices we reach w. The intervening
f layers all have nonstack
second inputs. Both sides of
each application along their
spines are nonstacks. Thus if
the proposed match in (1) leaves
n=df−t≥d−1 such left choices
to w, position d−2 cannot supply
the required right child n₀.

Assume 0≤n≤d−2. Put Z=L^{d−2}w,
the stripped result of its
second product. The match would
require

    L^{n+d−2}P(u) ≈ Z,
    u ≈ L^{d−n}w.                                          (3)

If V=n_j then Z=U_{j,f}(u).
For n≥2, the right side of the
second comparison still reaches
Z by at most d−2 further left
choices. It observes u at high
count by part 3 §2. For n=0,1
the same observation is available
because that side is already one
or two left choices into Z and
dj+d−1≥2. A free Z in this last
case could not have matched the
required J exposures. Thus (3)
contradicts part 3 §1.

If V=σ^p v, then

    Z=J(v,D_{p+1}(v,σ^f u)).

Here D with a subscript means
a delay. For n≥2 take the
remaining left choices to Z,
then R. Part 3 §2 gives the
same contradiction. At n=0 the
right child of Z is a nonstack
where n₀ was required.

## 3. One choice to w

At n=1, V=σ^p v, (3) forces
W ≈ Z, hence

    u ≈ v,        D_m(u,T) ≈ D_{p+1}(v,σ^f u).              (4)

If V₁ contains x but is not
y^a x, part 3 §3 excludes the
first equality. If V₁ contains
no x, p is bounded by B. Follow
d(p+1) left choices in the
second comparison. On the right
this gives u. On the left the
remaining layers still give a
high observation on u. In fact
the innermost result is rigid,
and at the layer m−2 the second
slot reveals σ^{m−2}u, as in
part 3 §2. Since p+1≤m−2 this
is available. This is impossible.

Finally for V₁=y^a x, a≥1, one
has p=f+a, v=u. Now T is the
rigid result of a high actions
on zero. It reveals u at count
at least m−2. In (4) follow
d times the smaller of m and
p+1 in left choices. If m=p+1
this compares T with u. If
m>p+1, the residual on the left
has its first input σ^{p+1}u
at the second slot, since T
was rigid. This again contradicts
comparison with u. If m<p+1,
T on the left must match a layer
with first argument σ^m u and
nonstack second argument. Its
slot two gives σ^m u. A free T
cannot match J. Otherwise L on
T gives u, and the corresponding
layer after L still displays
that prefix by d−3 left choices
and R. This also contradicts
part 3 §1, proving (1).
