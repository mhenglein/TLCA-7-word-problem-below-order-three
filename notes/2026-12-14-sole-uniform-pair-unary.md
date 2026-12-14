# Addresses to the first unary target

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-pair-prefix.md) · ordinary proof, part 2

Here I=R_t at t=m+a=f+c. Use the
[unary table](2026-12-14-sole-uniform-exits-unary.md).
Both XY and YX hold. In fact a>0
requires an x y and e>0 requires
a (y^s x) y with s≥2. Use the
[three address contributions](2026-12-14-sole-uniform-address-paths.md#2-how-to-compute-the-sets)
in each evaluation of A below.

## 1. Finite lists

For P and Q start as for D in
the second column, including
Q's outside R L^{df}. This time
keep all calls

    U_{i,t},   i≥0,          C_{t+1,j},   j>0.

At each selected call use the
address to its stripped result
in the evaluation of A. For I
itself this finishes the route.
Continue at a positive stack
as follows.

* From U_{i,t} with i>0 prepend
  L^{di} to the addresses within
  A at n_i,σ^t u. Select every
  x y bottom. It gives U_{i−1,t}.
* From C_{t+1,j} with j>0 prepend
  R L^{dt} to the addresses within
  A at σ^t u,n_j. Select every
  y x bottom. It gives U_{j−1,t}.

Use concatenation along a route,
keeping all minimum words from
each source. The initial stack
labels i,j are through h, since
the only stack in the boundary
assignment is n₀. Thus the list
has at most h+1 evaluations of A
along any route. All left runs
are affine and every route has
at most (h+2)² right choices.
Use r=2(h+2)² in part 1 and the
threshold from the original
address test with this r.

## 2. Justification

Only a high mixed call can be
the origin of a new I. Indeed a
ground or low unmarked rule cannot
reach I without P or Q, by first
returns before the next boundary
and the bounds on all other active
boundary rules. S introduces
only S. For the same reason no
other boundary can itself serve
as the origin. An opening of such
a rule can of course retain the
argument already containing a
high call.

In the boundary evaluation no
unmarked mixed name with a higher
score than t can occur, since t
is the maximum first return in the
first column. Even at positive
stacks a score below t cannot
suffice along a direct path.
By the two unlike bottoms the
only calls with score t are just
the displayed U,C, including the
direct I. All carry the formal
argument u itself. The high-count
calculation in [the first table
of the unary proof](2026-12-14-sole-uniform-exits-unary.md#1-through-a-positive-stack)
shows that continuing without
losing score from a U requires
x y, and from a C requires y x.
The scores at the other bottoms
of mixed type are smaller by at
least one. No later layer can
supply such a call, including
the two-nonstack layers in C,
which can add only S. The named
calls in the first layer persist
as subterms. The later layers
give exactly the displayed outside
left runs to the stripped result
of that layer.

For a minimum direct path trace
back from I to the calls supplying
it. Between successive selected
calls any opening that carries
the next origin in a copy of its
parameter can be crossed by its
all-left parameter path instead.
This replacement is direct and
strictly cheaper if the original
route to that copy used a right
choice. This is the same formal
argument calculation as [for D](2026-12-14-sole-uniform-address-paths.md#3-exactness-of-the-list),
including the mandatory first
R to enter the operand at a
two-nonstack product. A selected
high call has bare parameter so
cannot contain a different origin
in the parameter. At the root
of an inlined C or S its opening
uses no choice, and its possible
continuations are exactly those
already counted. No P or Q must
be opened along any parameter path
in the construction, since it
would have to contain a selected
call on its bare formal argument.
Consequently this gives exactly
the two minimum sets. Test them
and the D sets by part 1.
