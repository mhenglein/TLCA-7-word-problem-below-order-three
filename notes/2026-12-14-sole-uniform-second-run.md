# A second argument x separates a whole interval of matches

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-second-route.md) · [review](../reviews/sole-uniform-second.md) · ordinary theorem

Use the [first-return procedure](2026-12-14-sole-uniform-exits.md)
at P x y=x (y V₁ … V_d). Suppose
d≥3, V₁≠x, **V₂=x**. Require the
mixed bottom types of that procedure
since the other cases already have
decisions. There is no other condition
on V₁.

**Test.** In a pass still tied
compute both minimum address sets
from X_m and Y_f to the missing
second-family symbol D by the
[one-target calculation](2026-12-14-sole-uniform-address-paths.md).
Use its notation throughout.
Assume a required match of an old
term with different root.

* Equal minimum costs require
  X_m and Y_f to compare at their
  roots. This is impossible.
* When Y_f costs more, take any
  of its minimum words. The
  preceding prefix before the
  required X_m suffix has length
  the difference of the two
  minimum word lengths. A negative
  difference or a missing suffix
  already excludes comparison.
  The match is also impossible
  when this prefix is L^t in the
  ground pass or R L^t in the
  unary pass, 0≤t≤df.
* When X_m costs more in the
  unary pass, a required prefix
  L^t before a Y_f suffix is
  impossible for t>0, t≠d−1.
  At t=d−1 no exclusion by this
  clause is asserted.

A single excluded required match
suffices. Use the eventual affine
tests on the words and the
[original joint deletion](2026-12-14-sole-uniform-address-transport.md#4-joint-deletion)
with the bounds of the applicable
proof below. It suffices to impose
all previous lower bounds and

    min(m,f) > 4B(4h+23) + 50B + 2d(h+6) + 10.

Only sufficiently large H are
needed for deletion. If both
passes are resolved, possibly by
different tests, [finite support](2026-12-14-sole-uniform-exits-cut.md#5-finite-support)
and the finite comparison give a
uniform decision of unrestricted
βη conversion, including two
divergent inputs.

The [shifted stack obstruction](2026-12-14-sole-uniform-second-walk.md)
and [ground proof](2026-12-14-sole-uniform-second-ground.md)
use the zero at the second slot
in a fresh run. The [high observation
bound](2026-12-14-sole-uniform-second-origin.md)
and [unary proof](2026-12-14-sole-uniform-second-unary.md)
instead recover the parameter of
a visible high prefix. [Lean](SoleUniformOrigin.lean)
verifies the size argument with
the hypotheses detailed in the
review. These comparisons apply
at the forced position because
the formal selected copies of D
in both unary openings have their
respective parameters unchanged.
Equality at the free D identifies
those parameters.

## A family with arbitrary interior trees

Write T_i(x,y)=(x^{i+1} y) x
with right nested powers. Take
any i≥1. At positions 3≤j<k≤d
use a tree V_j and its interchange
V_k. Require the following.

* A contains some T_i(x,y), all
  such occurrences are inside V_j
  and there is no T_s(x,y) for s>i.
* The interchanged requirement
  holds with V_k.

These are tests on the entire A,
including its spine. All other
slots apart from the specified
second slot and V₁≠x are arbitrary
under these tests. In particular
the distinguished trees need not
have just one occurrence each.
For instance take any application
tree of the L(x,y) blocks from
[the preceding example](2026-12-14-sole-uniform-pair.md#exact-limit-of-this-test)
and use its interchange in the
later slot, subject to the same
exclusions on the other positions.

In both tables the two second
column entries are i, by the
location formula for D. At a tie
m=f. Inside the distinguished
slots the evaluated assignments
therefore agree after interchange.
At the first source the third
product already has a rigid
operator, since high y gives a
nonstack at slot one. At the
second source this holds from
the fourth product, since the
first product cannot give zero.
Thus, for the **same** set of
minimum interior words z, the
two sets consist of

    L^{d−j} R z,          G L^{df+d−k} R z,

where G is empty on the ground
and R in the unary pass. The
Y_f words cost more at large H.
Their forced prefix is G L^{df+j−k},
so the test succeeds uniformly.
This includes the last example
of [the sibling note](2026-12-14-sole-uniform-sibling.md)
with first slot (x x) (x x).

The general question remains
**open**. A natural next case
is when a necessary prefix has
already entered a slot of the
inner evaluation. Can one force
the same stack alignment after
turning right into a nested
application?
