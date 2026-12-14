# A left period obstruction at initial slots y,x

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-sibling-route.md) · ordinary proof, part 3

Here require V₁=y and V₂=x.
All other slots are arbitrary.
Use the tied pass and D alone,
with the hypotheses and notation
of [part 1](2026-12-14-sole-uniform-sibling-distance.md).
In particular d≥3 since we
need mixed bottoms. Raise the
threshold to have

    min(m,f)>50B+2dW+5.

Assume P=X_m has minimum direct
cost δ, allowing equality with
Q=Y_f. Start Q on an old argument
in the unary pass. Call

    γ = L^{df+d−2}        ground,
    γ = R L^{df+d−2}      unary.

After the outside actions we
are at the stripped value of

    w = A*(high, n₀),

where high is n_f in the ground
pass and σ^f u in the unary pass,
with u the parameter of Q.
The first two applications in
w give n₁ acting on high. This
is σ X_f, on u if unary. Every
later product on the spine has a
nonstack operator with a left
choice to its stripped term. In
particular at the third slot a
possible C on a zero stack has
only count one and is active.
Thus γ reaches X_f, on u if
applicable.

**Exclusion.** A prefix v of a
direct minimum word from Q to D
which is also a prefix of γ cannot
be the position of a P hit in
the transport argument. This
includes the empty prefix. Indeed
the direct minimum word from Q
cannot include all of γ. On
the formal start X_f is old, so
its further route to D would
need another assigned hit, or X_f
itself is P. Thus v is a proper
prefix of γ. The transport at a
P hit would give equality between
the residual of Q there and an
old P-rooted term. In the unary
pass the two parameters are equal
in the current equations. On the
suffix the target is the identical
free D on the respective parameter.
This follows from [the location of
the selected literal](2026-12-14-sole-uniform-address-paths.md#2-how-to-compute-the-sets).
Equality compares the arguments
of free unary names.

## 1. Ground

If the hit were possible, following
the remaining t>0 left choices
would give

    L^t X_m ≈ X_f.

For each active X_g here the first
d−1 left choices reach K(g,g).
Indeed y y uses n_g twice, and
its positive count does not affect
the left path through the second
product. K(g,g) has period dg−1
under L. Its outside n_{g−1} gives
d(g−1) choices, after which d−1
more reach K(g,g) again. Every
position has an exposed J and all
positions on this cycle are old
with root different from P,Q.
For the latter statement, first
the path back to K(g,g) uses
only J and active unary names
before that constant. The opening
of K(g,g) and those unary names
cannot introduce D. Use the same
literal cycle at each repetition.

If f>m then X_f is free, impossible.
If f=m the proposed equality gives
a positive left period for X_m
itself. At a sufficiently large
multiple of t its left descendant
is on the indicated old cycle.
It cannot reach D at cost δ,
by [last visits](2026-12-14-sole-uniform-address-transport.md#2-last-visits),
whereas X_m does.

If f<m then L^t K(m,m) ≈ K(f,f).
The common left orbit of classes
has periods dm−1 and df−1, hence
also d(m−f). Indeed shifting by
the difference and then by the
smaller period gives the larger
shift. Yet it contains at least
m−1 distinct classes. In the
outside layers of K(m,m), every
second input z is rigid, including
the initial A*(n_{m−1},n_m).
From the start of layer l the
choice L^{d−2} R gives n_l, since
the first two products are z z
and its rigid result acting on
n_l. This separates l=0,…,m−2,
and periodicity retains every
one on the shifted orbit. Now
m−1>d(m−f) because |m−f|≤2W.
This proves the contradiction.

## 2. Unary

For this proof extend L at a free
unary by taking its parameter.
This respects equality because
the root is then free. Any infinite
orbit under this choice from a
finite term is eventually low
in the following sense. At each
sufficiently late position no high
free R_f root occurs, and paths
with at most two right choices
and arbitrary intervening L cannot
observe a nonstack count above
40B. Count observations include
the raw children chosen before
stripping.

Indeed on an original J or unary
the walk takes finitely many left
steps to a proper subterm or
stops. Hence it reaches a ground
constant on an infinite orbit.
Every active ground opening uses
counts through 4B including after
edits. An exposure of a unary
of count p has counts through
max(2B,p+2h) in the template,
including prefix labels, by
[the high-count calculation](2026-12-14-sole-uniform-address-transport.md#1-a-bound-on-changes-of-parameter).
The same bounds on the actual
prefixes follow from that proof's
product bounds. Starting at a term
with all counts through k≥4B,
any run of L permits just one
increase by 4B. At a completed
unary walk the old bound applies
again at the original parameter,
and a ground opening also resets
the bound. A further single R
permits an increase by 4B. Thus
from the first ground constant
three runs and two right choices
keep all counts within 24B. This
proves the stated looser bound.

In particular any class periodic
under L and its whole orbit have
the low property. In contrast
S_g(u) at g=m or f has a high
observation within two right choices.
In its opening take R into the
g layers of D_g on σ^g u. The
first application of a layer
at g−1 gives a rigid result z.
Follow d(g−2) left choices to
the start of the layer at g−2,
then take L^{d−2} R. Since the
first two slots give z z and
its rigid result acting on σ^{g−2}u,
this last choice observes g−2
prefixes.

On R_g(u)=X_g(u) when active,
d−1 left choices give S_g(u)
and d give u. At the empty prefix
of γ, equality with Q would give
L P(u) ≈ u by one left choice,
as the parameters agree. This
makes u periodic with period d−1,
with S_m(u) on its orbit. That
contradicts the observation.

At a nonempty prefix, the remaining
t>0 choices of γ are all left,
so a hit would give

    L^t R_m(u) ≈ R_f(u).

If f≤m, take d more choices to
obtain L^t u ≈ u. The position
S_f(u) occurs on this orbit by
taking d−1 more choices from the
displayed equality, since t≥1.
If f>m and t<d then a J exposure
would equal a free R_f root.
If f>m and t≥d we have
L^{t−d}u ≈ R_f(u), so the extended
left choice makes u periodic
with a high free root on its
orbit. This completes the exclusion.

## 3. A finite test

For equality of minimum direct
costs the empty prefix suffices
to exclude comparison at the two
different roots. If Q costs more,
take any of its minimum words.
A required P suffix has the fixed
length of a minimum P word. If
what precedes it is a prefix of
γ, no such comparison is possible.
This includes all cases where the
difference in right counts is zero
in the ground pass or one in the
unary pass **and** the prefix is
on the stated initial segment.
Check by the affine comparisons
in [the original test](2026-12-14-sole-uniform-address-paths.md#4-effective-dependence-on-h).
The conclusion is again joint
deletion. When P costs more this
specific exclusion gives no test.

In particular **equal right counts
always suffice here**, as does
one extra right choice from Q
in the unary pass. To verify the
first assertion in the remaining
case where P costs more, a match
would put Q at a nonempty prefix
L^t of a minimum P word. We have
t<d−1 since L^{d−1} reaches the
old K(m,m) or S_m on an old
parameter. In the ground pass the
next df steps would have to be L,
again impossible. In the unary
pass compare the left children at
the match to obtain L^{t+1}R_m(u)
equal to u, using equality of the
parameters as before. If t+1<d
this makes u periodic with S_m(u)
on its orbit. This covers the
whole indicated range.

When Q costs more and the right
counts agree in the ground pass
the prefix is all L. In the unary
pass at one extra R it consists
of the initial R and then only L.
Thus the prefix of a proposed
match in either case must be a
prefix of γ, since no direct Q
word contains the whole γ as its
initial segment. With equal right
counts in the unary pass a nonempty
all-left prefix of Q is impossible
in the first place.
