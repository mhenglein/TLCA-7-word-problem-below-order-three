# When either maximum occurs on its own

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-slices-route.md) · [abstract Lean argument](SoleUniformSlices.lean)

**Result.** In a simultaneous positive tie,
an occurrence of either maximum in a part
without the other can suffice. One can use
different maxima for the two rows. No test
of the distances between runs in those parts
is required. This gives a uniform βη decision
under §1, even for two divergent inputs.

## 1. A test directly on the letter

Use P x y=x A, A=y x V₂ … V_d, d≥3, with
arbitrary V. Use the [numerical table](2026-12-14-sole-uniform-both.md#3-numerical-test-for-both-columns)
at its remaining tie. Write

    R>0,    A₀=C+G−R>0,    j=i+R−C,
    u=i+R=j+C,             v=i+G=j+A₀.

Use the E assignment (0,j) and the F
assignment (i−1,0). In **each** row mark
the following two kinds of application
in A. As always use all numerical records.

* X is a record (u,0).
* Y is a record (a,b) with b>0, minimum
  through h and weight max(a−1,b)=v.

The tie implies x y occurs, so this weight
is the right one. Both marks occur in each
row. The large i cancels in the tests. The
maximum of a row is taken over the entire A
before inspecting any smaller part.

Call a part **single** in its row if it
contains one or more marks, all of the same
kind. Use the following lists of parts.

| Row | Parts |
|---|---|
| E | y x by itself, then each V₂,…,V_d separately |
| F | (y x) V₂, then ((y x) V₂) V₃, then each V₄,…,V_d separately |

For **each** row require at least one of
these alternatives.

1. There is a single part in that row.
2. The X route passes the corresponding
   row of the [arbitrary-turn test](2026-12-14-sole-uniform-turns.md#2-the-test).

Choices in these two rows are independent.
Neither row needs to pass the older test
if both have single parts. In particular
C=0 gives the first E part. More generally,

* at C≤R the E row always passes by
  alternative 2, including C=0,
* at C>R+1 the F row always passes by
  alternative 2.

This is a sufficient test. The case of
both kinds in one part will be reconsidered
in §6.

## 2. Separating against two intermediate sets

Here is the new argument. Fix the stage
of [simultaneous assignment](2026-12-14-sole-uniform-direct.md#1-simultaneous-assignment)
and a finite ceiling, with both current
rules active and later separation assumed.
The two targets will be denoted X,Y as for
their marks. Each is a particular later
assigned symbol. Earlier and unassigned
roots are called low.

Use the original set T, the next set W and
two intermediate sets D_X,D_Y. Assume

1. T ⊆ D_c ⊆ W for c=X,Y. In D_c the
   target c is absent. All these sets are
   subterm closed.
2. Low root steps preserve T and both D_c.
   Lower and current root steps preserve W.
   Projections transfer across equality,
   and in W a later root can match only
   the same symbol. The two current roots
   cannot match one another in W.
3. For each c a path from D_c reaches c
   without an earlier later root. Any path
   of this kind starting at a current root
   in D_c either works with the same length
   on every instance of **that** symbol in
   D_c or gives a shorter path to c from
   somewhere in D_c.

For a unary symbol the last assertion is
by formal substitution up to the first
visit to the argument. A suffix from that
argument is shorter and starts in D_c.
This includes reaching the argument as the
very last step. Constant roots have only
one instance. See also [shortest paths](2026-12-14-sole-uniform-shortest.md).

**Lemma.** If an instance of one current
symbol in T is equal to a low term in T,
the other symbol has no such match in
either intermediate set.

Indeed fix c. Among paths from D_c as in
(3) take a shortest. Its length is positive.
It cannot start at a low root, by (2).
Thus it starts at a current symbol and
works at every instance of that symbol
in D_c by (3). If such an instance were
equal to a low term there, transfer the
path to that term. Both sides stay in W
and cannot visit any later root before
the endpoint by (2). At the end they
have the same later symbol. Taking away
the initial step on the low side gives
a shorter path from D_c, a contradiction.
So at most one of the two symbols has a
low match in D_c. The given match in T
is a match in both D_c, proving the lemma.

### A sufficient condition on chosen paths

From each current symbol in T choose a
path to **either** target such that all
proper intermediate roots are low. At
each proper intermediate position t impose
the following conditions on matches to
current roots in T.

* A match to the starting symbol implies
  t equals the original start, including
  its argument up to equality.
* A match to the other symbol implies
  t belongs to D_X or D_Y.

Then both current symbols separate in T.
Suppose one has a representative with
a different root symbol in T. By (2) this representative is low.
Follow the chosen path, carrying along the
low representative. After each step the
matching side is still in T. At an
intermediate step a later root is impossible
by (2). A match to the starting symbol
allows replacement with the original low
representative. A match to the other symbol
is impossible by the lemma, since t has
low root and belongs to an intermediate
set containing the matching side too.
The endpoint must now have a representative
with the same target root in T, impossible.

[Lean](SoleUniformSlices.lean) proves this
one-stage implication, using strict descent
on path lengths in place of choosing the
shortest one. The code uses basic, wide and
side for T,W and D. Guard.back and
Guard.intervene are the two conditions on
proper positions. Access supplies (3).
No comparison of actual shortest distances
is an input to the algorithm.

## 3. The concrete sets

Run the proof twice, from the
[two-square construction](2026-12-14-sole-uniform-both.md#5-two-applications-of-the-same-order).
First use the positive restriction on K.
Second use the resulting finite K
restriction and bound the unary rows.
Use a finite ceiling on the assigned
roots each time.

| Application | E source | F source | X target | Y target |
|---|---|---|---|---|
| Ground | K(1,j) | K(i,0) | K(u,0) | K(1,v) |
| Unary | U_j | Z_{i−1} | Z_{u−1} | U_v |

Write f,p for bounds on the two coordinates.
In the ground case these are the F index
and the positive weight at minimum ≤h.
In the unary case these are the shifted
Z index and the U index. The sets are

    T   :   u−1, v−1       W   :   u, v
    D_X :   u−1, v         D_Y :   u, v−1.

The earlier lower bounds on i still apply.
Use all the [turn bounds](2026-12-14-sole-uniform-turns.md#1-left-paths-in-a-single-v)
and the enlarged right allowance of §4
here. The inputs belong to the initial T
for the respective applications.

**Closure.** At earlier E and F roots
both new coordinates are bounded by u−1,
v−1. At current ones the bounds are u,v.
Noncolumn projections preserve the
corresponding individual bounds, with the
fixed exceptions absorbed at the baseline.
This is exactly the use of §5 of the
two-square argument. Parameters are
retained within the sets to which they
belong. This proves (1) and the closure
part of (2), including at both D sets.
We do **not** require either current rule
to preserve a D set. Higher separation
comes from the descending induction, since
all later stages include W. For distinctness
of the two current symbols use the entrance
exclusions of the turn proof, valid even
on arbitrary rigid arguments. In particular
at the U_j root every immediate right
child of its first d−1 attachments reaches
K or the parameter quickly if rigid.
Comparing just the first position to
Z_{i−1} is excluded by
[§§3–4 of the direct proof](2026-12-14-sole-uniform-direct.md#3-two-bounded-observations-after-the-ground-cut),
before any identification of the parameters.

**Access.** Paths to the two targets
exist from both roots, by the effect of
the marked records described next. In
particular there is a start in T in
each case. For a unary example use any
permitted rigid parameter, for instance
a small K. For all paths projection up
to reaching the argument commutes with
substitution, including at a ceiling.
Thus (3) holds.

## 4. Following either mark to its target

On either application use the entrance
and the steps within V from
[the turn proof](2026-12-14-sole-uniform-turns.md#why-these-are-the-only-paths-to-test).
Each mark has star value in its numerical
assignment. The resulting product is a
nonstack, so the path through its ancestors
and the same entrance work unchanged. When
the mark is the initial y x in the E row
take d−1 left choices. The only additional
possibility is a mark **at** (y x) V₂
in the F row. Here y x supplies the high
number i and V₂ must supply a positive low
t. It is a Y mark and v=i−1. Stop the
entrance at offset di−2 on the ground
and at Rt followed by di−2 left choices
in the unary calculation. These are the
products at that very record. The entrance
exclusions up to it use no assumption on
V₂, by the [last-argument calculation](2026-12-14-sole-uniform-direct-last.md).

An X mark gives its assigned target
immediately after stripping. For a Y
mark the possibilities with t positive
through h are

    (v+1,t)      or      (t,v).

Follow these instructions, also to check
that one does not have to guard a literal
return to a current symbol.

### Ground Y

In the first orientation take the usual
left walk from K(v+1,t) to K(t,v).
From K(t,v) at t>1 follow an x y in its
inner A to K(t−1,v). Such an occurrence
exists and both its assignments are
positive. Arrive at K(1,v). These are
the positive routes of §3 of the
two-square proof. In more detail, take the
outer layers on the left to the inner
A, then take the branch carrying the
chosen literal. Exposures and stripping
retain that branch. A positive left stack
on a nonstack leads to that nonstack
through the prescribed layers. A nonstack
operator leads to the stripped operator
on the left, and on a nonstack operand
to that stripped operand through the
right branch. At the second spine product,
if reached with a selected operand, use
this latter step with the singly prefixed
first product. There is no intervening
K before the selected literal. Every
proper K on this continuation has both
coordinates positive and first coordinate
greater than one, so is low and unassigned.

### Unary Y

For the first orientation start with

    (σ^{v+1} r) · n_t.

Go right and take dv left choices to
A*(σ^v r,n_t), then d−1 left choices
to H_t(σ^v r). The second orientation
already gives that H_t after stripping.
For t=1 this is U_v(r). For t>1 take
d(t−1) left choices to

    A*(n_{t−1},σ^v r).

Choose any occurrence of x y here.
The first product on the spine is
rigid and the occurrence is in a V.
It gives σH_{t−1}(σ^v r). Take its
branch through the enclosing products,
using the same instructions as before,
and continue. A designated y y cannot
be a proper ancestor of x y. Thus each
stage reduces t, reaching U_v(r)
on the original parameter. At t=2
the d preliminary left choices are the
ones from U₀ to the sole inner layer.

### Guards common to all these paths

Before the first record we have the
same low literal roots as on the
arbitrary-turn paths. In the unary
calculation high label occurrences in
the opening are directly on the formal
parameter. The continuations through H_t
also have only literal J or low unary
roots before the endpoint. Indeed the
d-step descents through a final U use
U₀ when there is a further rigid layer.
High labels on the hole cannot be
proper ancestors of the selected copy.
The intermediate products are traversed
before entering any other subexpression.
Thus all proper intermediate roots are low.

Parameter recovery and the same-source
return condition now follow from the
[right-turn lemma](2026-12-14-sole-uniform-inherit.md).
For the unary calculation take

    b=(h+5)^2

in place of h+4 there, increasing the
lower bounds on i,j so that both u and v
exceed D′+bg there, with D′=D+(b+1)g.
The entrance and descent to a mark take
at most h+4 right choices. One more
suffices for the first orientation of Y.
Each of fewer than h further iterations
uses at most h+1 right choices to x y,
one at the spine and at most one per
proper ancestor in a V. Large layer
counts do not count as right choices.
All paths on a hole are formal and fit
the next set under substitution in it.
This verifies both directions of the
parameter comparison when required.
On the ground a return to the starting
constant requires no parameter argument.

## 5. Why the part suffices

Alternative 2 of §1 supplies the
other-symbol guard directly. The older
turn proof uses only the chosen row for
that exclusion. Its parameter comparison
can always use the unrestricted X path
of the opposite row, independently of
the chosen paths here.

Now choose any mark in a single part.
On the entrance up to the turn into the
slot, or the corresponding second-product
position, there is no other-symbol match
by the same entrance proof. The argument
for a Y mark has the identical entrance
and a short path to a later target to
recover the parameter where needed. The
remaining positions need only belong to
**one** intermediate set.

* At an X mark it suffices to stay in D_Y,
  since the single part has no Y mark.
* At a Y mark it suffices to stay in D_X,
  since the single part has no X mark.

Here and below these membership claims
are for instantiation on an argument
from T. In the ordinary entrance with
an attached V the turned-to value is the
evaluation of that V. The tables in
§§3–4 of the two-square proof bound
each coordinate separately on this
subtree using only the records it
contains. Indeed all other ground K added
are small or diagonal. All other high
unary occurrences come from mixed
products at the recorded pairs, with
the same weight as upper bound. The
calculation for a subexpression is the
one used within the body. It adds no
missing maximum. This proves the claimed
membership on direct entry.

Here are all the special entries.

* In the E row at the initial y x
  the argument is already finished.
  At e=2 on the ground, after turning
  right there are d extra left choices
  through the layer on F_j and the
  selected nonstack. F_j introduces no
  positive weight. When using a Y mark
  here we require j<u. At C=0 instead
  choose the initial y x, as is always
  possible. In the unary calculation
  at e=2 there is no extra layer.
* At f=2 a mark inside V₂ gives a
  nonstack operand. On the ground
  the extra H_i on it adds only small
  or diagonal K. In the unary calculation
  the extra operator σ^i r acts on that
  nonstack with no new U or Z. At a Y
  mark on the second product itself
  the product still belongs to D_X,
  since its record has positive second
  coordinate. Use the indicated path
  from the second product in §4.
* At f=3 the extra ground layer on
  entering V₃ can use the stripped
  **second product** too. This explains
  the overlapping parts in §1. Its
  support is bounded using all records
  of (y x) V₂, including a possible
  Y mark at the root of that product.
  The next layer acts on two nonstacks.
  It adds no new K. The unary entrance
  at f=3 goes directly to V₃.
  For a single part ending at V₃
  with all marks inside its first
  two products one can use the
  smaller part instead.

After any of these entries all proper
roots on the remaining path are low,
so closure alone preserves that D set.
In particular no new observation test
on the positive Y continuations is
necessary. This establishes the second
guard of §2. Apply the lemma and descend
at an arbitrary finite proof ceiling.
Every finite proof is admitted at some
ceiling. The two deletions, remaining
finite bounds and [finite decision](2026-12-14-sole-uniform-spines.md)
are exactly those in §6 of the two-square
proof. This proves the stated result.

## 6. Scope and a remaining obstruction

The [common list](2026-12-14-sole-uniform-suffix.md#6-there-really-can-be-a-common-list)
now passes directly. On the E assignment
V₅ has X but no Y. On the F assignment
the part through V₂ has X but no Y.
Thus all the lists may agree. The sibling
test used there is unnecessary.

For an example requiring the Y alternative
of the part test put

    B = (y² x) y,       D = (y y) (y³ x),
    V₂ = B D,           V₃ = (x x) (x y),
    V₄ = (y³ y) (y³ x).

The table gives C=0, R=A₀=1, G=2.
In the F row the unique X is B. In V₂
it has D as a sibling carrying Y.
Its route starts at f=2 with l=d−1 and
goes left once to the terminal. The
turn test rejects at C=0. The part
ending at V₃ still has both marks.
But in the F row V₄ has just Y,
from the pair (3,i+2). Use the two
positive decrements in §4. In the E
row the initial y x suffices.

Remove V₄. The four numerical offsets
are unchanged, but now there is no
single F part and the F turn test still
rejects. The test gives no verdict for
this letter. There is a sharper question.
At an actual competing match the term
must have **both** maxima when separation
fails. Can one exclude that match by
comparing which child carries each of
the two maxima? The [general problem](../research/questions/Q005.md)
is open.
