# Two tied roots with direct jumps

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](2026-12-14-sole-uniform-direct-route.md) · ordinary proof for review

Consider the positive tie in the [two-square
argument](2026-12-14-sole-uniform-both.md). Thus

    P x y=x (y x V₂ … V_d),     R>0,    A₀=C+G−R>0.

The offsets are exactly those of its §3.
We obtain a uniform decision on both input
trees, even when both diverge, under the
following additional conditions.

* Some V_e=(x^C y) x at e≥3.
* Some V_f=(y^{R+1} x) y at f≥4.
* V_d is not x^u y for any u≥0.

The four unit increases in §6 there meet all three
conditions at e=3, f=d=5. Other V are arbitrary.
Here f denotes a **position**, independent of the
bound denoted by f in that proof.

## 1. Simultaneous assignment

Use a running index i, and set j=i+R−C. Use both
bounds of the previous proof together, with

    F index ≤ i+R−1,     positive weight ≤ j+A₀−1.

Call the resulting set T_i. Work twice. First
use E_j=K(1,j) and F_i=K(i,0) after the positive
restriction. Then after the finite K restriction
use U_j and Z_{i−1} in those roles, counting
the latter with the shift as before. In each
application assign **both** roots to the same
stage i. Earlier and unassigned roots preserve
T_i, while both current roots preserve T_{i+1}.
These assertions are exactly the table inequalities
in §5 there. Take i large enough for the baseline
there and the additional inequalities below.
Both current roots will have paths to the same
later label of index i+R, absent from T_i.

Here is the descent criterion. Take the paths
from the assigned roots. Before the endpoint
the chosen paths have no later root. In the finite-ceiling descent below, assume
later separation and check

1. the two assigned symbols cannot match each
   other, on any permitted parameters,
2. at any proper intermediate point neither
   assigned symbol can match there, with one
   exception. For a constant path a match to
   the very same constant as at the start
   is allowed.

Use a finite ceiling on assigned rules as in
[shortest paths](2026-12-14-sole-uniform-shortest.md).
An omitted rule matches only its own symbol.
Descending, suppose a source equals a term
in T_i with a different root. Carry the latter
along the path. The selected side stays in
T_{i+1}. The matching side stays in T_i since
by (1) and (2) it can use only earlier or
unassigned rules. Indeed a match to a later
root before the endpoint is excluded by
separation at its stage, which contains both
current terms. In the one allowed exception
replace the matching constant by the original
different term using transitivity. At the
endpoint later separation forces the absent
label in T_i, a contradiction. An exclusion proved even in
full equality remains valid at the ceiling,
since deleting rules only reduces equality.
In one case in §4 we also use the hypothesis
of later separation, with a matching root
in T_i and the chosen position in T_{i+1}. Every finite proof survives some
ceiling, proving separation without it.

## 2. Ground jumps

Write L,Rt for left and right child at an
exposed J, with offsets on a left walk counted
from zero. In this section follow the stack
or star observations of the positive cut.
Take i,j≥12. The two paths are

    E_j   L^{d−e}            Rt strip   F_{i+R},
    F_i   L^{d(i−1)+d−f}     Rt strip   F_{i+R}.

Indeed at E_j the second product is rigid,
so e≥3 suffices for an attached right value.
At F_i the third is rigid, so use f≥4. Its
outer i−1 layers take exactly d left steps
each. The selected numerical pairs give in
both cases σ F_{i+R}. The prefix cannot match
a rigid root.

Recall the long run starting at F_t. It has
at least d(t−1) entries W₀ through W_{t−2},
and a second such run starts at offset dt−2,
even if that point is not itself a K root.
There is a zero at offset d−1 in a run and
none between d and d(t−1)−1 inclusive. In
particular two such runs cannot start at
distinct offsets differing by at most 4d
on the same sequence when t≥12 for each.
The later compulsory zero rules this out.

At E_j the first F_j is reached in d−1 left
steps. Thus neither at the start nor at any
rigid point of its path can F_i match, since
the two runs would start d−1−u steps apart
at offset u≤d−e. This difference is strictly
positive and <d.

A proposed E_j match at offset u on the F_i
path would put the F_j run at v=u+d−1, so

    d−1 ≤ v ≤ di−f+d−1.

If v+d−1<d(i−1) the compulsory zero already
fails in the first run. Otherwise v is within
4d of di−2. The run comparison at the second
start forces v=di−2, hence u=d(i−1)−1.
That observation is i−2 at the end of W_{i−2}.
Here the operand of the layer is rigid since
d≥4. At E_j the first observation is a star
or a numeral through h. Indeed V_d is not
x^a y, leaving only a pure x comb for a
numerical result. Take i>h+2, a contradiction.

This proves the criterion in the first application.
Bound K and Q as in §6 of the previous proof.
All subsequent calculations use these rules,
with the separated constants inert, and initially
all the unary rules active.

## 3. Two bounded observations after the ground cut

Now record on each left walk the nonstack prefix count
of the right child at each exposed J, using a star
for a stack. These observations are preserved by
equality. A left walk from any rigid value eventually
reaches a K. Each step outside the constants either
descends in syntax or lies on one of the fixed paths
to a unary parameter, including the d choices at U.
Calculate the following finite bound P.

List each active ground constant and all positions
on its left walk before the next K, including the
initial position. For all positions on this finite
list take the maximum of

* their observed prefix counts,
* every prefix count on the left walk from the
  stripped right child, when it is a nonstack,
  until first reaching K.

Include zero. This is a finite syntactic calculation
using single exposures. Thus counts from any K
along a left walk are at most P, and the same
holds after any number of left choices, one
right choice, stripping and further left choices.
This includes walks meeting more than one K.

For n≥2 the right child of Z_{n−1}(r) is c₀(r)
where m=n−1 and

    c_m = A*(σ^m r,n₀),    c_k = A*(σ^k r,c_{k+1})    (k<m).

Its left length to r is λ(n)=dn−1. The first
product of c_m is σ^{m+1} r. The second product
is rigid with stripped operator as exposed left
child. Thus c_m has length d−1. At each k<m
the operator c_{k+1} of the first product is
rigid. This adds exactly d steps with observation
k at the last step. In particular observation
n−2 occurs at offset dn−d−1, exactly d steps
before r.

On a periodic trajectory of classes under L,
every left observation is at most P, by eventual
entry into the ground list. Also no class there
equals a Z_{n−1} application with n−2>P.
Indeed the same class occurs arbitrarily late,
and taking one right before going left would
give the forbidden observation n−2.

### Excluding Z matches

Set B=10(d+1)(h+2)^2. Take i,j sufficiently
large that for n=i,j

    n−2>P,       dn−d−1>2B.

Consider a rigid position on parameter r whose
left child leads to r by s left steps. Suppose
its right child is a stack or has a positive
prefix. It cannot match Z_{n−1}(w), since
that right child must be rigid. In the rigid
case assume any of the following.

* The right child reaches a ground K by at
  most B left choices.
* It reaches r by t≤s+B left choices. If
  s>B also require an observation >P among
  the last B steps of the left child's path
  to r.

The match is again impossible. In the ground
case use the observation n−2 in the right
child, at an offset greater than B. In the
second case substitute the left child for w
up to equality. Comparing the two right sides
and projecting t times makes r equal to
a context returning to r by

    λ(n)+s−t ≥ λ(n)−B > B

left steps. If s≤B then t≤2B and the high
observation n−2 still lies on the return
path. Otherwise the last B steps of the
left child remain there. Both conclusions
contradict periodicity. The test treats r
as an arbitrary rigid argument. It needs
no cancellation at that argument.

## 4. Two unary jumps

Use these paths, with common target Z_{i+R−1}(r).

    U_j(r)       L^{d−e}                Rt
    Z_{i−1}(r)   Rt L^{d(i−1)+d−f}     Rt

The slot e on the first path and f on the
second give (σ^{i+R}r) · n₀, the desired
literal on r. There are no later roots
before either endpoint. Only exposed spine
positions are used before the last right.

### Where could a Z match?

On the first path consider the whole opening
of U_j(r), including all its left positions
with at least two steps left to r. Its left
child at such a position has length ≤d−1
to r. The stripped right argument, when not
a stack, reaches r or a K in at most B steps.
Indeed on one zero and one prefixed nonstack
an argument subtree of height a has stripped
left length to the parameter or K at most
a(1+dh). Induct on that subtree. Two stacks
may give a literal, a nonstack operator adds
one to its stripped length, a zero adds no
length, and a positive left stack n_t adds
dt with t≤h. A designated S adds one. These
estimates refer to the walk after stripping,
irrespective of initial prefix count. The
test of §3 excludes Z_{n−1} for n=i,j here.
In particular the two assigned roots cannot
match one another.

For the second path work with m=i−1 in §3.
Start at c₀ and test **every** position on its
left walk with at least two steps left to r.
In c_m these are the attached arguments
V_d through V₃. Use the same bounded argument
calculation, this time with zero at y.

In an earlier layer c_k the left child at
each product has length s at least the length
of c_{k+1} to r. Its right argument is σ^k r
at the first product. Elsewhere it is an
argument on the two nonstacks σ^k r,c_{k+1},
with stripped left length to r at most
h plus the length of c_{k+1} by height
induction. Thus t≤s+B whenever needed.
If s>B then its path includes the last
high observation i−2, exactly d steps from
r. This proves the remaining hypotheses
of the test. No Z_{n−1} match is possible
on these positions, again for n=i,j.

### Where could a U match?

Let T be a proper intermediate point on either
path. Its left length l to r is at least two.
Assume T≈U_j(w).

1. For l>d project d−1 left steps. On the
   U side this gives Z_{j−1}(w). The other
   position still has at least two steps to
   r and was just excluded. It is important
   here to have tested positions **beyond**
   the last right turn on the left walk.
2. At l=d on the second path the point is
   the very first product in c_{m−1},
   J(c_m,σ^{m−1} r). Its right count is
   m−1=i−2. At U_j the right argument is
   V_d on zero and σ^j w. Except for x^u y
   every nonstack result has prefix count
   at most h+2. Only a left zero can add
   to an existing count, and a positive
   stack gives at most two on its own.
   Thus i>h+4 excludes this case. On the
   first path length d occurs only at the
   initial root.
3. Suppose l<d. Here use the separation
   already proved at **later stages of the
   ceiling induction**. Take the remaining
   path L^a Rt from T to the selected target.
   In the first path l−a=e, and in the
   second l−a=f−1. Thus a≤d−4. Following
   the same choices from U_j(w) reaches
   a literal right argument of its opening.
   Neither side has left T_{i+1}. Since the
   target is later, the matching argument
   must itself have root Z_{i+R−1}. By the
   high-label calculation of §4 of the
   two-square proof it is on w. Here w is
   the actual parameter of the matching
   term in T_i, and the selected argument
   is a value in the formal template before
   substitution. It cannot be a bare hole
   or a prefixed hole. Indeed a bare or
   prefixed w lies in T_i and cannot have
   that later root. Hence the selected
   high occurrence is a new label of the
   opening. Equality at these target roots
   implies w≈r, by the parameter comparison
   at an active or inert unary name.
   Now project l left choices from T and
   U_j(w). This makes r equal to a residual
   with d−l>0 steps to w≈r. The residual
   path contains Z_{j−1}(w), contradicting
   the periodic trajectory test of §3.

In case 3 the exclusion is made during descent.
The periodic trajectory contradiction itself
uses full equality, which contains ceiling
equality. Thus the descent criterion applies.
Free both intervals of assigned labels as in
§6 of the two-square proof. The remaining
S bound and finite decision there apply
unchanged.

This resolves the two simultaneous assignments
under the stated position conditions. The new
issue for nested maximizers is whether they
admit analogous paths, in particular if an
entry to a direct right argument has to be
replaced by a path past other large layers.
The [general question](../research/questions/Q005.md)
remains open.
