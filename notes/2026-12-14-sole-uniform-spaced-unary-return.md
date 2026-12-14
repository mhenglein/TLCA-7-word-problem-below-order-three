# A barrier for a large prefix

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 5](2026-12-14-sole-uniform-spaced-unary-system.md) · ordinary proof, part 6

In this part use full ordinary
unary equations with the fixed
ground data. All exclusions
therefore hold also under
ordinary ceilings. For an ambient
extra system use the [collapse](2026-12-14-sole-uniform-passive.md#2-necessary-observations-with-extra-symbols).
Explicitly send ambient h to n₀,
raw roots to an inert rigid symbol
and W_c to a ground name with
the mapped opening if active.
Keep ordinary symbols. The new
ground bodies use levels through
g by part 5. This respects the
equations and preserves Φ_r of
a new symbolic expression as
Φ on the collapsed argument.
Conclusions identifying actual
parameters at a chosen ceiling
will always use actual projections
there, never inversion of collapse.

Put

    a=6g,     B=10g,     k=20g,     M=30g,     N≥100g.

We can repeat the proof with
larger g. Use L,F as in part 1,
stripping prefixes between
choices. A high observation
retains the actual right count.

## 1. Bounds

From E_j at j≥g an arbitrary
left walk raises the bound by
at most g. Indeed at a unary root
the original parameter is reached
after at most d choices and any
earlier position is within its
opening. At K reset to g. At a
literal J descend to a subterm.
An individual F also costs at
most g. This proves a bound of
j+(2m+1)g with at most m right
choices. Likewise if all counts
above j in the starting expression
are on bare arguments in E_B,
all counts above j+(2m+1)g
are still on arguments in E_B.
Use the bare-parameter estimate
of part 5 at each exposure.
For this last assertion take
j≥B. The same absolute left
bound holds on symbolic paths
until a raw position, starting
at O_j. A W body costs only g
in total and its left walk ends
at the raw first product.

Call an arbitrary left walk
followed by F observing a count
above B and stripping it a jump.
At any representative its output
agrees with a proper subterm.
Indeed use the argument for
[high observations](2026-12-14-sole-uniform-second-origin.md#1-an-argument-of-smaller-size)
with g as opening cost and
the chosen representative in
place of the minimum one. More
explicitly, start at bound g for
the property that larger counts
have a proper subterm as argument.
One left run and one F cost 2g
more. The property now holds
at 3g<B. In particular there
is no cycle of left steps and
jumps containing a jump. Evaluate
on syntax. Before reaching ground
every left run through a unary
goes to a proper subterm, and
a jump partway through incorporates
the preceding left steps in that
same jump. At a literal J take
a proper subterm. After a ground
name no jump can occur by the
absolute bound.

An **action** of level m is the
product of σ^m s on any operand,
including a designated square,
using parameter s. It exposes
J(s,D(s,0,m,v)). For each
0≤l≤m−2 take

    F, then dl+d−2 left choices, then F.                   (1)

This gives σ^l s. The layers
through l have rigid second
input and reveal the level in
slot two. In particular every
raw image has the test at N−2.
An image of W has an immediate
high F child on r. Any U_m
with m large also has an action
of level m after d−1 choices.

## 2. Disjointness

For a nonpure x in D_B no Φx
agrees with a term in E_M.
Suppose there is a common reduct
of least size in such a comparison.
A special value has too many
prefixes. A raw or W image fails
the preceding tests from E_M.
At an ordinary prefix use the
smaller stripped comparison.
At a surviving ordinary name
use its parameter. In the remaining
case compare actual children at
a common J. The nonpure side
has a nonpure child still in D_B.

If both opposing children are
in E_M this suffices. This
covers J and all ground names.
It also covers ordinary unary
indices through M−g. At larger
U the right child is the actual
prefix σ^m s, still in E_M.
For a nonpure right child this
suffices. If only the left is
nonpure then the right must be
pure with bound B, impossible
at count m. Here we use that
the symbolic exposure remains
in D_B.

At S or Z of index above M−g
use (1) at k. On the E_M side
these choices are through literal
J nodes after the initial opening.
On the symbolic side no pure
position can intervene since
from E_B the remaining path
cannot supply k. Neither raw
nor W can intervene since their
tests would give count ≥N−2
from E_M within four right
choices. Thus the exposures are
literal specializations of nonpure
symbolic ones. At the endpoint
h_c is impossible by count.
The k prefixes must be on an
ordinary nonpure rigid expression
since k>B. Its stripped image
has a smaller common reduct with
s in E_M. This contradiction
proves disjointness.

## 3. Nonreturn and a mixed path

No nonpure rigid image as in
§2 agrees with r. We give the
walk also needed for the next
exclusion, adapting [the projection
proof](2026-12-14-sole-uniform-unary-return.md#2-a-projection-with-no-infinite-escape).

Define π on exposed classes to
take L unless all of the following
hold, when it takes F and strips.

* The left class has an E_B
  representative.
* The right child is a nonstack.
* The class has no presentation
  as S_m, Z_m or the first product
  of U_m, m≥k+2, on an E_B
  representative.

There is no infinite path of
π, L and jumps avoiding classes
represented in E_M. Indeed at
literal J and at jumps use proper
subterms as in §1. At Q,S,Z
a π deviation takes us into E_M
by replacing the parameter with
its E_B representative, since
the high indices are excluded.
Here k+2+g<M. At U a deviation
on the left path implies that
the parameter has an E_{B+g}
representative by the remaining
left steps. If the index is at
least k+2 and the deviation is
before the first product, the
left child would also lead to
an action with test k, impossible
from E_B within two right choices.
At the first product itself
the third guard excludes this
deviation. Including this product
matters since it can be a literal
J. At smaller index substitute
the E_{B+g} representative in
the U opening to see that the
deviation enters E_M. With no
deviation one reaches a proper
parameter. This proves the
assertion by finite descent.

If r has no representative in E_M,
π leads from any nonpure rigid
image to r in a positive finite
number of steps, avoiding E_M.
At raw go left to r. At W or
an ordinary unary with nonpure
argument, all left children up
to the parameter or raw endpoint
are nonpure by the literal path,
so go left by §2. At J with a
nonpure left child likewise go
left. At J with pure left g₀
and nonpure right w, the first
two conditions hold. To check
the third suppose a forbidden
presentation exists. Take (1)
at k. A pure position on the
formal path after entering w
cannot finish it. A raw or W
image there would have a test
at count ≥N−2 on r, in at most
four total right choices from
the forbidden presentation.
But every level above B+g in
its template is directly on an
argument in E_B, including the
first-product case by part 5.
Section 1 would give r represented
in E_B. Thus the calculation
continues symbolically and at
the end the k prefixes must be
on a nonpure argument matching
g₀, impossible by §2. This gives
the right choice, continuing in
a proper symbolic subterm or
reaching r at a high value.
The walk assertion follows by
descent on the symbolic expression.
If r agreed with such an image,
§2 would exclude a representative
in E_M for r and repetition would
contradict finite descent. This
proves nonreturn.

One consequence is especially
useful. If t leads by L, possibly
in zero steps, to a nonpure
rigid image, a jump from r to
t of count above M+4g is
impossible. For r represented
in E_M use the level bound.
Otherwise use the path from t
to the image, then π to r.
To justify avoidance of E_M on
the initial L segment use §2
with M+g in place of M. Its proof
still works since N−2>M+10g
and M−g>k+2. Hence an earlier
E_M representative is impossible
by the left bound. Repetition
would be the forbidden mixed
path.

## 4. Recognizing an action on r

A raw image cannot equal a nonraw
rigid image from D_B. For a pure
one use §2. A nonpure formal left
child would equate its image to r,
excluded by §3. This leaves a J
with pure left child in E_B and
nonpure right child. Use (1)
at k. A raw or W position after
the first F through the test
position leads left to r within
d choices. This is impossible
since the same left walk would
still have the observation at
k+2 on r, giving a cycle with
a jump. The spare 2d choices
suffice. Thus the test proceeds
symbolically, as a pure position
cannot supply k from E_B. Its
endpoint gives k prefixes on a
nonpure expression matching r.
This proves the exclusion.

The same proof excludes every
action on r of level m≥k+4
against a nonraw rigid image
from D_B. For a pure term at
bound B already test k. The
remaining argument used only
the left child r and tests at
k and k+2.
