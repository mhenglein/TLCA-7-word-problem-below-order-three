# Recognizing a boundary argument without a bound on turns

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-pump-route.md) · ordinary proof

Keep the setting of [unary reflection](2026-12-14-sole-uniform-unary-lift.md)
for P x y=x (y x V₂ … V_d), d≥3, all V
arbitrary. Fix the finite K restriction,
an allowed bound b on stacks, Q and K,
and all unary equations. Allow additional
inert rigid constants, including a fresh z.
The lemmas use no bound on the size or
levels of a rigid input r. Use equality ≈
in this system throughout, including
any additional constants, with no ceiling
on unary openings.

Write Z(j,r) for Z_{j−1}(r). Call U_j
and Z(j,−) labels with index j. S is
not a label in this terminology. Put

    T_i = all terms with label indices ≤i.

There is no bound here on nonstack
prefixes or S indices. For fixed w and
large i, call the labels with i−w<j≤i
the boundary. We want to recognize the
parameter in a boundary match without
restricting the length of paths on which
it could have appeared.

## 1. Constants and syntax

Use precisely the symbolic terms of
[part one](2026-12-14-sole-uniform-unary-lift.md#1-a-high-nonstack)
of the unary proof. Thus h_c denotes
σ^{N+c} r, R_c(v) denotes the rigid
product of this value on the image of
v, T_c a designated high square, W_c
the high U. The T with a symbolic
subscript denoting a square is unrelated
to the set T_i above. Write Φ_r for
specialization and sometimes just Φ.
Changing the subscript on Φ changes
only the parameter, with the same N.

In contrast to D_B in the earlier proof
we also use a smaller set O_a. Require
all **ordinary** levels to be ≤a anywhere
in the symbolic syntax, counting ordinary
prefixes, S and labels with the same
conventions as before. Do not charge
anything for h,R,T,W themselves. Every
O_a term is in D_a. Use the following
constants. All are effective given P,
the finite restriction and b.

* Enlarge g of part one to include P′
  of [the high return lemma](2026-12-14-sole-uniform-turns.md#4-two-observations-in-the-unary-system)
  and 100(d+1)(h+2)². Here h≥1 bounds
  the heights of the slots V.
* Take a=6g, B=10g, k=B+6g and
  M=k+3g+5. Require N≥M+40g+20,
  and boundary indices j≥N+10g+10.
  We also use the tests with the high
  floor lowered to N−1. When N is
  decreased by one the lower bound on
  it need only hold with 39g in place
  of 40g.
* We may use [the disjointness
  proof](2026-12-14-sole-uniform-unary-return.md#1-disjointness-from-bounded-terms)
  also with M+2g in place of M. Indeed
  the gap to N still suffices for its
  secondary test, while m>M+2g−g
  implies m≥k+2. Thus a nonpure
  member of D_B has no representative
  in E_{M+2g} after specialization.

The earlier proofs allow additional
inert rigid constants. Treat those as
extra stopping points with level zero,
like inactive K. All statements about
left walks that enter a ground list now
also permit stopping there.

## 2. Mixing high observations with the projection

Call an observation followed by stripping
a **jump** here when it takes any number
of left steps followed by Rt, with a
nonstack prefix count >B at that last
step. Use the proof-only projection π
of [part two §2](2026-12-14-sole-uniform-unary-return.md#2-a-projection-with-no-infinite-escape)
with B,k,M as chosen above.

**Lemma.** There is no infinite path of
π steps, left steps and jumps avoiding
the classes represented in E_M.

Read such a path on an ordinary finite
representative. At a literal J a π or
left step takes a proper subterm, after
stripping as necessary. Any jump from
this J also takes a proper subterm by
the proof of the high return lemma. At
K or an inert constant we are already
in E_M. At S,Z,Q a π deviation right
enters E_M. A left step takes the
parameter and a jump again takes a
proper subterm.

At U follow its d-step left spine until
a deviation or arrival at its proper
parameter. A π deviation right enters
E_M by the same proof as in part two,
including an early deviation before the
first product is reached. A jump after
any initial segment of that spine is a
jump from the original U, since all
preceding moves were left. Thus it takes
a proper subterm of the original U.
This gives strict descent in at most
d moves outside E_M. All these moves
are defined on classes, so the argument
can always restart from the indicated
proper subterm.

We also use the following two consequences.

1. Suppose y leads left to Φu for a
   nonpure rigid u in D_B, in any finite
   number of steps, possibly zero.
   No position on this path is represented
   in E_M. Otherwise Φu would have a
   representative in E_{M+g} by the
   left bound of part one. If r itself
   is outside E_M up to equality, π
   then leads from Φu to r, staying
   outside E_M by the nonpure argument
   of part two §2. That argument only
   needs the assumption on r until its
   final contradiction. Consequently
   **no** jump from r of count >M+5g can
   reach y. For r represented in E_M
   this is the observation bound. For
   r outside it repetition would
   contradict the lemma.
2. No cycle consisting only of left steps
   and jumps can contain a jump. Indeed
   until reaching a K we have the same
   descent, now without any π deviation.
   After reaching K every left observation
   is bounded by B and no jump is possible.
   This version needs only counts >B.

In all these assertions reaching a value
means reaching its class.

## 3. Two short tests

Recall the following bound on the
immediate right children during the first
d−1 left steps at U_j(s), at **any** index.
These are the slots V_l(n₀,σ^j s).
Any rigid one of them reaches s or a K
by at most h(1+dh) left steps. As in
[the turn proof](2026-12-14-sole-uniform-turns.md#5-reading-the-same-table-in-unary-terms),
with stripping, an application contributes
one step along the operator at a nonstack
operator. At a positive stack t on a
nonstack use dt steps along the operand,
where t≤h here. A zero stack adds no
step, and a pair of stacks with positive
operator ends at K. The designated square
takes one step when used. A nonstack
prefix count in a slot is at most h+2
or at least j on s. This last assertion
is for high j and follows from the
zero-comb calculation.

It follows that for m>2g the term
C_m(u,v), including Z(m,u), or S_m(u)
cannot match any of these d−1 positions
at U, even on an unrelated parameter.
Indeed the left child u would lead by
left steps to s. The opposing right child
must be rigid and leads quickly to s or
a K. But the right child on the C side
has σ^{m−2}u at left offset d(m−1)−1,
later than this arrival. After K this
is impossible. From s it gives a cycle
of left steps and a jump back to u.
Here use consequence 2 of §2 with the
jump threshold reduced from B to g,
allowed by the very same proof since
g≥P′.

In particular two boundary labels can
agree only at the same symbol and index
on equal parameters. Unlike types are
excluded by this short test. Two Z
instances have equal parameters from
their left children. The right delays
reach that parameter by dj−1 left steps,
with a last predecessor having a high
test. Thus the lengths agree by the
[periodic trajectory test](2026-12-14-sole-uniform-unary-lift.md#4-observations-along-a-bounded-number-of-turns).
For U take d−1 left steps to Z first.

We need a further elementary observation
about the specialization of symbolic
terms in O_a. For a right child encountered
after any number of left choices, a count
>B, if observed before entering a copy
of r, is directly on r. More precisely
the stripped child is r, or this observation
is already on the left walk starting
at r. This also holds from O_{a+2g}
with B as chosen above.

Indeed follow the literal left walk
until r. At J only h_c can supply so
many prefixes. At ordinary U even
a numerical slot has at most
a+2g+h+2<B prefixes. At W any high
slot count is directly on r. At raw,
S,Z,Q the right child is rigid. At
a ground K use the ground bound.
Taking left children through the U
or W spine uses their parameters or
the listed first products. In this
calculation there is no need to visit
the interior of a raw right delay.

## 4. Recognition

**Lemma.** Let x be a symbolic rigid
term in O_a. If Φ_r x is equal to
U_j(s) or Z(j,s) at a boundary index,
then s≈r. Moreover Φ_z x is equal to
that same label on z for a fresh inert
rigid z. No bound on x other than the
ordinary levels and b is needed.

First treat Z and allow O_{a+g} as
well. A pure x cannot supply the test
at j−2. A raw term gives r at once
from the left child. At every other
root expose the J. Its children are
symbolic in O_{a+2g}. The left child
has image equal to s. In the right
child the Z test at j−2 gives σ^{j−2}s
up to equality after d(j−1)−1 left
steps and one right step. By §3 this
either identifies s with r, or yields
a jump from r to s. If the left child
is nonpure, the jump is impossible
by §2 consequence 1.

A pure left child leaves only the case
x=J(g₀,v) with g₀ in E_B and v nonpure.
If r has a representative in E_M the
jump is again impossible by the count.
Otherwise this equality is precisely
what the guard argument in [part two
§2](2026-12-14-sole-uniform-unary-return.md#2-a-projection-with-no-infinite-escape)
excludes, using s≈g₀. Indeed a test at
k cannot finish on a pure child, cannot
enter a raw or W image since the second
test would put r in E_B up to equality,
and cannot match a nonpure stripped
argument to g₀. This uses D_B only.

For U take d−1 left steps towards Z.
No raw image can occur earlier by the
short test of §3. A pure position cannot
supply the high test. Thus all steps
specialize literally. Through ordinary
spines the allowance is only g in all,
as in the left bound of part one.
At W the spine has the new first product
R_c(n₀) and slots with only small ordinary
levels. The symbolic term reached is in
O_{a+g}, so the Z argument applies.

Finally write the high label on r as
the image of W_{j−N} or R_{j−N}(n₀).
By [part three](2026-12-14-sole-uniform-unary-equal.md)
the comparison has a symbolic common
reduct. Specialize instead on z at the
same floor N. Each symbolic rule preserves
ordinary equality there. This gives the
last assertion, including for x not
originally obtained from a word.

The [next step](2026-12-14-sole-uniform-prune.md)
will transport an arbitrary representative
in T_i. The lemma here does not require
that the opposing argument itself have
any bound.
