# An entire list must agree

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](2026-12-14-sole-uniform-suffix-route.md) · ordinary proof for review

In the positive tie of the
[spacing proof](2026-12-14-sole-uniform-spacing.md)
assume d≥3 and C>0. Thus

    j=i+R−C,      i+R=j+C>j,      R>0,      A₀=C+G−R>0.

Keep both syntax selections of §1 there, but
**drop both spacing inequalities**. This note
gives a uniform decision for both input words
under a weaker list test. As before there is
no termination hypothesis on either input.

## 1. The test

First check whether the maximum F record
(y^{R+1} x) y has an allowed selection in
V₂. Here and below an allowed selection uses
the three lines of the earlier table regardless
of the spacings. In a particular slot there is
at most one such selection in a row. Two
choices would have to diverge at an application
whose operator is numerical and contains a
record, which is impossible.

* If there is no such selection in V₂, take
  any allowed F selection. No spacing condition
  is needed.
* Otherwise use that selection in V₂. Write
  its list as an initial bounded part of total
  length g₀ followed by large blocks of lengths
  dN each with its following bounded part of
  length g. Use the list

      D = (di−2, di+g₀, dN₁+g₁, …, dN_m+g_m).

  For the E selection discard its initial
  bounded part and take the analogous list

      E = (dM₁+h₁, …, dM_l+h_l).

  Require that D is **not a suffix** of E,
  using any E selection meeting this test.

Each entry has the same linear part di.
The test is finite and independent of i.
In particular it passes if the E selection
has at most one large operator, or if
j≥i, since the first entry of D is di−2
and all E entries are ≥dj. At any suffix
equality there must be at least two more
large operators on the E list than in V₂.

Use both assignments, sets and bounds of the
spacing proof with its choice of B, and the
entrance and suffix paths there. Increase i
if necessary so all further inequalities
below hold. No new path is needed. We give
the new exclusion tests.

## 2. The ground walk

The earlier proof excludes the other current
root up to the right choice or the entry at
H_i. The remainder is left-only to F_{i+R},
from now on ignoring the initial stripping.
It suffices to consider a **proper** position
on this remaining path matching the other
current symbol. Transport this remaining
walk to that matching root in the ceiling
system. The two terms stay in T_{i+1}
until the endpoint, and there is no earlier
visit to a later assigned root. At the end
both have root F_{i+R}. These facts use
higher separation as in
[the simultaneous criterion](2026-12-14-sole-uniform-direct.md#1-simultaneous-assignment).

The **last** K opened on the matching side
must be F_i. Indeed the only unary steps
on a left walk lead to the parameter,
without any new K on that path. At a
positive K(p,q), q>0, the next literal
on the left is K(q,p−1). To reach the
specified endpoint this way would require
E_{i+R}, later since C>0. At an F root
earlier than i the index bound and fixed
exceptions exclude the endpoint. Later
ones cannot be visited. This also explains
why the full F bound, including fixed small
records, is essential.

### The first literal after F_i

At F_i the first run and short part take
di−2 choices. A numerical V₂ giving n_t
then has first literal K(i,t), never the
target. On a nonstack V₂ enter H_i, then
in di choices reach stripped V₂. Within
V₂ take the stripped left walk to the first
K. If both arguments are numeric, the
only possible target record is
(y^{R+1} x) y by the numerical test.
At a nonstack operator one exposed left
step gives its stripped value. At a stack
on a nonstack operand n_t contributes dt
left steps, zero included. This gives
exactly the three choices of §1, including
the large operators in the numerical case.
No auxiliary constant is inserted on
that walk. The first literal is F_{i+R}
if and only if V₂ admits the F selection,
and then the number of choices is |D|,
the **sum** of the entries of D.

Thus, without the V₂ selection neither
side can match the other current root on
the suffix. If the selection exists, the
chosen F walk has length |D|. No proper
position can match E_j, since the matching
walk would have to visit F_i and still
take |D| further steps. On the E walk a
match to F_i would require the remaining
length to equal |D|, since the left walk
is deterministic and the first visit to
the target must be at the endpoint.

The proposed position on E is a large
start by the zero test in §2 of the
spacing proof. On the two sides compare
the next large starts, including the
terminal as the last start. From aligned
starts, the distances to the two next
starts differ by at most 4B. They have
to agree, since the later compulsory zero
would contradict the earlier run otherwise.
At the terminal use the full left observations
to test that zero if the ceiling omits a
required rule. The absence of an earlier
later root is still known by the ceiling
argument. Iterating, the terminals occur
at the same point and the lists agree
entry for entry. This contradicts §1.
The ground cut now follows as before.

## 3. Reading a unary suffix

In this part the endpoint is the label
Z_{i+R−1} on parameter r. Work at the
unary stage after the ground restriction.
Keep lower and current rules active up to a
finite ceiling and assume higher separation.
Write L,Rt as before. Use the
[right-turn lemma](2026-12-14-sole-uniform-inherit.md)
with b=h+4 and its enlarged baseline D′,
unrelated to the list D. Take i,j above
D′+2bg+10, where g here is the one-turn
rise bound of that lemma, and retain the
previous largeness requirements.

The projection paths of the spacing proof
exist independently of its inequalities.
Its entrance exclusions still hold. We need
only exclude a match to the other assigned
root on the remaining rigid suffix after
entering the selected V. For f=2 its
extra initial large operator is covered
by the entrance test. At any proposed
match the parameters agree in ceiling
equality. We can therefore compare to
the other assigned root **on r itself**.
The short-return replacement for a match
to the same root remains available.

On either suffix there are now only L and
Rt choices. Transfer them to the matching
side without changing representatives
further. Both terms stay in T_{i+1}. Their
first later roots occur at the common
endpoint. On **both** tracks we have the
following properties.

1. No visited position equals r. The
   no-return conclusion of §2 of the
   right-turn lemma applies on the
   selected track, also at the endpoint
   by its zero-step path. Transfer across
   equality to the matching track.
2. At each proper position the choice
   is Rt exactly when its left child
   equals r in ceiling equality. This
   describes the chosen directions without
   requiring an algorithm for that equality.
   Indeed at a right turn on the selected
   suffix the large operator has left child
   r. Conversely an L choice cannot lead
   to r by property 1.
3. Each right choice goes to a rigid
   expression on which at least B left
   choices follow. On its left walk the
   right count at offset d(N−1)−1 is
   N−2>P for the corresponding large N,
   with d(N−1)−1>2B. This is the observation
   in §3 of the spacing proof. It is
   preserved under equality in the full
   system with the ground cut held fixed.

A **right exclusion** follows. A position
whose exposed right child is a stack,
has positive prefix count, or reaches K
or r in ≤B left choices cannot take Rt.
The first two cases fail shape and arrival
at K fails property 3 by the bound P. To
test arrival at r, use the ceiling. A
first intervening later root would already
contradict higher separation since the
opposite walk has only J roots in this
initial interval. Thus arrival at r would
violate property 1.

## 4. The last source of the high label

Run the matching path also on its formal
hole. It cannot enter that hole by property
1. Substitution cannot change a root
before that event. In particular it ends
at the required high label. Every high
label above D′ on this formal walk is on
the hole, by §3 of the right-turn lemma.

Trace the **literal occurrence** of the
terminal back along the matching side.
Projections through syntax only discard
branches. At a projected unary opening
an occurrence in a copy of the argument
comes from that argument before the step.
Otherwise a new occurrence was made by
the rule. No ground rule can supply the
terminal. The walk starts at a current
label on the formal hole, which has no
literal terminal inside. Consequently
some step introduces a new literal
Z_{i+R−1} of the required index, carried
from that step through the rest of the
walk. By the table, the only possible
introducing roots are U_j and Z_{i−1}.
All such roots are on the original hole.

The introduction cannot supply the carried
copy from U_j. Along the first d−1 left
choices there, each left child reached
has a path back to r passing through the
high Z_{j−1}. Equality of such a child
with r would violate the periodic left
test of [§3 of the direct proof](2026-12-14-sole-uniform-direct.md#3-two-bounded-observations-after-the-ground-cut).
Thus property 2 requires L at each of
those positions. At the end only Z_{j−1}
on the hole remains, and j<i+R. No new
copy from the U_j opening is retained.
If that Z is later, the walk was already
impossible before its endpoint.

Therefore some visit to Z_{i−1} supplies
the carried literal. From its first step
on, the corresponding residual templates
must **contain** that literal throughout.
We next show that the remaining choices
from this visit are forced.

### The forced walk

At Z_{i−1} take Rt by property 2. Its
first d(i−1) layers require L throughout
to the core A*(σ^{i−1}r,n₀). Each such
left child retains the selected occurrence
and cannot equal r. Here and below this
last test is an application of no-return.
For precision, choose any maximum record
that supplied a carried literal in the
formal opening. There is a path to this
occurrence as in §3 of the right-turn
lemma, with at most h+4 rights even when
a syntax selection under §1 is unavailable.
Every child cited on this path has the
same short access to the target, and no
later root is needed before the terminal.

In the core, arguments at slots d down to
3 have stripped left lengths to r or K
at most h(1+dh) when nonstack. Thus the
right exclusion requires L. The second
product is forced to contain the carried
literal. Its operator is σ^i r. If V₂
supplies a stack, the second product could
give only Z_{i−1} at zero, and at a positive
stack the mixed calculation supplies U
and no Z. Hence V₂ supplies a nonstack v,
and the product gives a right choice at
a large operator with N=i. Its d i left
steps to stripped v are required. Again
each left child on those layers retains
the literal with short access to it, so
is unequal to r.

Within V₂ continue on subexpressions whose
evaluations contain the high literal.
In this assignment it can be introduced
only at the specified maximum record.
A zero operator merely adds a prefix.
At any other proper ancestor use the
following alternatives.

* If the operator contains the record,
  it is a nonstack. The exposed left
  child is the stripped operator. It
  cannot equal r by the short path to
  its record, so L is forced.
* Otherwise the selected record has to
  be in the operand, a nonstack. A positive
  stack operator n_t forces dt left choices
  to the stripped operand. Each left child
  retains the record with a short route.
  A high numerical operator corresponds
  to σ^N r. Take Rt by property 2, then
  dN left choices to the stripped operand
  by the same short-route test.
* The only remaining possibility has
  operator σ^p w, with w rigid and p≤h+2,
  whose stripped value has no such record.
  Indeed the only unbounded prefix counts
  in a V come from high numerical results.
  The right child in the product leads
  through dp left choices to the stripped
  operand. From there at most h(1+dh)
  choices reach K or r. Since the sum
  is below B, the right exclusion forces
  L. This would lose the carried literal,
  a contradiction.

When distinguishing numerical from
nonnumerical operators here, use the
numerical test on (i−1,0), as in
[§4 of the two-square proof](2026-12-14-sole-uniform-both.md#4-the-unary-table).
At a nonnumerical operator the stripped
nonstack on the formal side may have
any shape. The prefix bound alone suffices.
Short access used in these cases can be
through any retained maximum record. If
several copies are present the chosen
left child need only retain one of them
to force the direction.

This proves that a V₂ selection is necessary.
The forced choices from the supplying Z_{i−1}
are exactly

    Rt L^{D₁} Rt L^{D₂} … Rt L^{D_{m+2}},

where the D entries are counted in order
from one. The initial Rt and di−2 choices
reach the second product. The next Rt
has di left choices followed by the
initial bounded entries. Each remaining
large operator has one right choice and
the specified number of left choices.
There is no prefix at the final Z root.

## 5. Finishing the unary comparison

If V₂ has no selection the preceding argument
already excludes both competing matches.
Otherwise the F path is exactly the walk
just displayed from the assigned Z_{i−1}.
A proper suffix cannot match U_j since its
transport would have to visit Z_{i−1} and
still make the complete walk.

On the E path a match to Z_{i−1} means that
the remaining direction word **is** this
complete walk. To see this, compare the
selected remaining path and the displayed
walk starting at equal roots on r. Before
the earlier endpoint each chooses right
exactly when the exposed left child equals
r. For the displayed walk on the F source
this follows from the same no-return test
on all its left choices and its literal
left child r at right choices. In particular
it holds even on the initial projection to
the second product when that product carries
the target. Therefore corresponding directions
agree and preserve equality. The two endpoints
must occur simultaneously by higher separation.
The displayed walk has no earlier later root,
even if Z_{i−1} also had other paths to
later labels.

Thus the proposed position on E has a right
choice and must be a large operator of its
list. The successive numbers of left choices
until the next right or the terminal have
to be D, contradicting the suffix test.
This proves the needed exclusions. The
remaining same-symbol returns use parameter
agreement as before, and both finite cuts
and the final comparison follow.

## 6. There really can be a common list

Take d=5 and use

    V₂ = (y² x) y,          V₃ = (x x) (x y),
    V₄ = (y y) (y x),       V₅ = y ((((x y) ((x² y) x)) x) x x).

In the last formula all trailing x arguments
associate to the left. Equivalently form
W=(x y) ((x² y) x) and take V₅=y (W x x x).
The table gives C=2, A₀=1, R=1 and G=0.
Indeed the four maxima come respectively
from the inner record of V₅ and the roots
of V₃, V₂, V₄. No other subtree gives a
larger entry. Now j=i−1. In V₅ take the
outer y, three appends and then x y as
operators. The resulting list is

    (dj+3, d(j+1)) = (di−2,di) = D.

This case fails the earlier E spacing test
and the new suffix test.
Still the walk after the outer y cannot
match the F source. On the ground track,
after dj steps its right child is n₀,
whereas in the F walk the right child is
V₅ evaluated at n_{i−1},n₀, a prefixed
nonstack. The corresponding unary test
uses Rt then dj steps with exactly the
same distinction. Thus equality of the
lists is genuinely possible and is **not**
a certificate of a match. In this example
the list has no other candidate suffix.
The extra test therefore gives the two
exclusions as well.

Can the right children always distinguish
the paths at a common list, or is a second
path needed? This test also leaves open
arbitrary routes through nonnumerical
operators. At C=0 only the previous tests
apply here. The [general problem](../research/questions/Q005.md)
is open.
