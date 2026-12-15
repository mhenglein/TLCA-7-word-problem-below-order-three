# Reading the end of an application by two right choices

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-wrap-route.md) · [review](../reviews/sole-uniform-wrap.md) · ordinary theorem

**Uniform decision.** Given a
single letter

    P x y = x (y V₁ … V_{d−1} (B y)),      d≥4,

and two finite nonempty application
trees on it, decide their untyped
βη conversion under the following
conditions. Either or both words
may diverge.

1. B has at least three applications
   on its left spine. In other
   words B=z W₁ … W_m where z
   is x or y and m≥3.
2. In the earlier slots at least
   one x is a whole slot or a
   right child. Let ρ be the
   minimum number of left edges
   within a slot to such an x.
   In B every x which is a right
   child takes at least ρ left
   edges from the root of B.
3. If V_t=y then V_{d−t}≠y,
   for 1≤t<d.

These are finite syntax tests.
For example if any earlier
slot ends in x on the right,
condition 2 holds automatically.
If every slot is a nonleaf then
condition 3 holds automatically.
There is no requirement on the
two growth tables.

## Algorithm

At V₁=x use [the earlier decision](2026-12-14-sole-uniform-two.md).
Otherwise compute h, the height
of the body after the outer x.
Take the [procedure for a literal
last y](2026-12-14-sole-uniform-final-y.md#procedure)
from step 2 on the **actual** body,
using 3h as the height bound
throughout. Use ρ as above.
Evaluate the two words, compute
the ground bound H₀ and retain
the measured indices through
H₀+3h+1. Compute both unary
scales from these ground data
and take the resulting unary
bound H₁. Use the same finite
support and [comparison](2026-12-14-sole-uniform-spines.md).
This requires no search for
eventual behavior of the letter.

[Part 1](2026-12-14-sole-uniform-wrap-paths.md)
checks the new costs. Every
layer now gives its actual
second input by two right
choices. Entering the operator
B costs a left choice, preventing
a premature observation.
[Part 2](2026-12-14-sole-uniform-wrap-marks.md)
checks the exceptional positions
on the left walks. An earlier y
could already give the arbitrary
end after one right choice.
A matching boundary term would
need a complementary y or,
in a separate case involving x,
a cycle of two strict decreases.
[Part 3](2026-12-14-sole-uniform-wrap-retention.md)
verifies the two cutoff arguments.
Thus the procedure is exact.

## Why the third condition appears

With d=5, V₁=V₄=y and
B=y V₁ V₂ V₃, the body
is literally two identical
copies of B y applied to
each other. A boundary term
can occur at the first product
of the last layer at unbounded
depth, even though two right
choices always recover the end.
[Lean](SoleUniformWrap.lean)
checks the collision under
the product laws. This refutes
the intermediate exclusion
without condition 3. Necessity
of that condition for a decision
does not follow.

The [unrestricted problem](../research/questions/Q005.md)
remains **open**. Can the proof
move a small representative
through a repeated occurrence
of this very mark?
