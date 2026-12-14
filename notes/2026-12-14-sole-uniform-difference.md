# Distances to two later targets

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](2026-12-14-sole-uniform-direct-route.md) · base `2e1e803c5a3f310ee8aee78db070c3fec65fb761`

**Two results.** Nonconstant differences of shortest
distances can separate two assigned symbols even
when one is closer to both targets. Constant
differences allow a computable family of abstract
rules whose equality problem is undecidable uniformly
in the family. This concerns the hypotheses of the
[shortest-path argument](2026-12-14-sole-uniform-shortest.md),
**not** a reduction to one binary letter.

## 1. Hypotheses

Use the increasing stages T_k, projections, syntax
with no tests on an argument, finite proof
ceilings and stability from the shortest-path proof,
with the following changes. At each k assign two
different symbols A_k,B_k. They can be constants or
unary names. Their roots cannot match each other
in T_k. At each stage choose a nonempty finite list
of target symbols X of strictly higher stages, each
absent from T_k. A target includes its particular
symbol, even if two belong to the same stage.
Require that from each source there is a path to
each target X with no higher-stage root before
the endpoint. Compute paths on an inert argument
for unary sources. Denote these formal shortest
distances at the current k by

    a(X) from A_k,       b(X) from B_k.

They are positive and finite. Given effective finitely branching projections,
recognizable higher roots and promised reachability,
breadth first search computes them, stopping paths
at higher roots. This search does not certify source
inequivalence or the hypotheses at all large stages. No bound on the
size of an equality proof is supplied.

**Claim.** Suppose that at each stage either the
two functions agree, or their difference is
nonconstant on the chosen list. Then each assigned
root matches only the same symbol in T_k.

## 2. Proof by displacement

Descend with a finite ceiling, assuming separation
at higher stages. Distances for paths avoiding
higher roots before the endpoint transfer in
both directions between equal terms in T_{k+1}.
At each step both current terms stay there, a
higher root on one side would force the same
root on the other, and the endpoint symbol is
preserved by higher separation. These are just
the transport steps of the shortest-path proof.
A formal path to X on a rigid hole works on
every parameter. No path from T_k has length
below min(a(X),b(X)). Indeed a shortest path
over all starts in T_k must begin at an assigned
symbol, by closure of T_k at lower roots. It
cannot enter that start's original parameter,
since this gives a shorter path from T_k.
Thus the path is formal.

If a source attains the minimum at any X, it
separates. Otherwise a different representative
could match its formal shortest path. A lower
root would give a shorter path from T_k after
the first step. A higher root cannot match,
and the other source was excluded by hypothesis.

The only remaining case, up to symmetry, has

    δ(X)=b(X)−a(X)>0    for every X,

with different values. Choose X,Y with δ(X)<δ(Y).
Suppose B_k(r) matches a different root t in T_k,
writing the parameter only when present. Then t
has lower root. Follow a formal shortest B_k
path to X with its match from t. On the matching
path take the **last** vertex still in T_k,
at distance i from t.

* We have i≥1 because the lower initial root
  preserves T_k and X is absent. This last vertex
  has an assigned root by the same closure.
* Its suffix cannot enter its own argument,
  which belongs to T_k by subterm closure.
  Hence it is formal from that root. The suffix
  has length b(X)−i<b(X), so the root must be
  A_k and i≤δ(X).
* From this A_k take its formal path to Y of
  length a(Y). Transport it to the corresponding
  vertex on the B_k path. That vertex is still
  a proper formal expression on the original
  hole if any, since the selected B_k path was
  formal. The continuation cannot enter r or
  even end by entering r. Otherwise a suffix
  of length <a(Y) would reach Y from T_k.
  Thus this continuation is formal too.

Consequently b(Y)≤i+a(Y), contrary to i≤δ(X)<δ(Y).
All arguments also work for constants by omitting
the parameter test. Descending from any finite
ceiling and then admitting every finite proof
proves the claim. Rule deletion still needs the
appropriate common-reduct argument for recovery
of parameters. In particular §§1–2 do not give
a general criterion for systems with a strictly
positive constant difference.

## 3. A uniform obstruction even at width two

Let M be an input machine with a fixed starting
configuration. Use finite ground terms over a free
inert constant d, a free binary constructor J and
A_k,B_k at k≥0. Put

    A_k → J(A_{k+1}, J(B_{k+1},B_{k+1})),
    B_k → J(J(A_{k+1}, J(B_{k+1},Q_{k+1})), d),

where Q_{k+1} abbreviates B_{k+1} if M has halted
by step k, and J(A_{k+1},d) otherwise. This is
a total effective presentation, by bounded simulation.
There is no rule for a Q symbol. All rules have
constant left sides and there is one per name.
Common reducts characterize equality. One can
for example use the diamond property for parallel
expansion, with identical steps at a common root
and independent steps at disjoint roots.

Let T_k allow indices through k. The frontier
consists of just the two current constants,
and the two targets are A_{k+1},B_{k+1}.
All earlier rules preserve T_k. Both current
rules preserve T_{k+1}. The source roots
are distinct even up to equality, since
their right children expose J and d respectively.
Distances from A_k to the targets are 1 and 2.
From B_k they are 2 and 3. All four walks
reach the desired targets before any other
assigned root. The difference is always one.

Yet for every k

    B_k ≈ J(A_k,d)     iff     M eventually halts.

If M has halted by step k the two sides have
an immediate common reduct, using the root
of B_k on one side and the A_k child on the
other. Otherwise they are equal if and only
if B_{k+1}≈J(A_{k+1},d), by congruence and
projection. This proves sufficiency by finite
backward induction. For necessity, when M never
halts, a common reduct would induce a **strictly
smaller** common reduct for the next pair.
Indeed its left child must be a J since B_k
has to open, so A_k must open too. In the
common left child go right twice to obtain
the common reduct of Q_{k+1} and B_{k+1}.
This cannot continue in a finite tree.

Thus a uniform decision under these abstract
conditions alone would decide halting. Equivalently,
one could supply a program and its input to this
construction and decide whether it halts. The usual
diagonal contradiction runs a program that loops
when its own code on that code is predicted to
halt and halts otherwise. Bounded simulation in the
presentation does not call a halting test.

For a **fixed** M the situation is different.
In the nonhalting case the assignment is stationary.
If M halts, only a finite initial segment depends
on the time taken. More generally the next section
shows how to decide each fixed bounded-width system
under a finite truncation assumption.

## 4. A nonuniform decision for a fixed ground system

Here use only ground constants opening to J, with
free constructor J, as in §3. Fix an effective
system. Assume uniformly enumerable nested,
subterm-closed sets T_j exhausting all inputs.
Assign every active constant to a stage. Require
each earlier root and each J in T_j to preserve
T_j under child choices. If any permanently active
unassigned roots are allowed, impose the same
condition on them. Suppose
there are at most W currently or later assigned
constants in T_j, for a fixed W independent
of j. Assume that equality R_n with assignments
above n omitted is uniformly decidable for all
finite n. These assumptions hold in §3 with
W=2. There one can even expand to the ceiling
directly in each finite comparison.

Call a representative in T_j **low** if its
root is neither a current nor a later assignment.
For n≥j count the R_n classes meeting T_j
and having no low representative there. This
count is at most W and cannot increase with n.

**Event bound.** Every strict enlargement
from R_n to R_{n+1} on T_j strictly decreases
the count. Suppose there is a strict enlargement
without a decrease. Call a term visible if it
is R_n equal to a member of T_j. Choose visible
x,y with a new equality, minimizing the size
of a common reduct under the rules through
n+1. Their old classes each have a low
representative, since merging any counted
class with another visible class would decrease
the count. Neither x nor y can itself be a
newly activated constant. Such a constant
was inert in R_n and could have no old low
representative.

A retained common constant would force identical
roots, since the openings give J. At a J common
reduct, the corresponding exposed children of
x and y are visible. To see this project their
**old** equalities to low representatives,
whose children stay in T_j. The exposures of
x,y in this step use old rules, and the two
child pairs have smaller common reducts in
the new system. One of these pairs must
have been unequal before, since otherwise
congruence and the old openings give x R_n y.
This contradicts minimality.

Let E(j,n) be a strict enlargement at n≥j.
This is uniformly semidecidable by enumeration
of pairs in T_j and the two truncation decisions.
If E(k,n) holds then E(j,n) holds for k≤j≤n.
Put c_j equal to the number of events at j.
By the bound, c_j≤W. For this fixed system take
two integers

    C = limsup c_j,      J₀ such that c_j≤C for all j≥J₀.

Given an input pair find k with both terms in
T_k by dovetailing. Search in parallel for a
j≥max(k,J₀) with C distinct witnessed events.
Such j occur arbitrarily far out. Choose N≥j
larger than all their second indices, using
N=j if C=0. No event E(k,n) at n≥N is possible,
since it would yield another event at j.
Therefore R_N decides the input pair. Every
full equality has a finite proof, so passing
from bounded proof ceilings loses nothing.

This is the same kind of nonuniform step as
in [the per-letter restriction](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5d1998d83a21c3ca8eff4bd714b25e87add670a6/notes/2026-12-14-sole-boundary.md).
It counts strict changes of the restricted
relation. All operations after choosing the
two integers are uniform. By §3 no uniform
choice for all these abstract systems can
follow just from the width and two exits.
This does not refute the possibility of a
choice for the particular numerical rules
arising from letters.

## 5. What if the width is unbounded?

Even a single computable system suffices for
undecidability when target offsets may vary
without a width bound. Fix an enumeration
of machine and input pairs. Number the stages
k=2^e(2t+1) for e,t≥0. Use the rules of §3
with next index s(k)=k+2^{e+1} everywhere in
place of k+1. Use the test of the e-th pair
for t steps in the abbreviation.

Let T_k allow d, J, both symbols at all
indices through k and both at s(l) for l<k.
The sets have finite alphabets and preserve
the required closures. The successor function
is injective, so both current targets are
absent. Both still have the same shortest
distances in §3. At stages k=2^m the
outstanding indices include k+2^e from predecessors
k−2^e for every 0≤e<m, giving unbounded width. Truncations
are decidable by expansion. But

    B_{2^e} ≈ J(A_{2^e},d)

decides whether the e-th pair halts, by the
identical common-reduct argument.

These examples have programmable dependence
on the stage. No encoding of this dependence
by a single letter has been established.
The next concrete question is whether the
two distance differences in the remaining
letter ties can actually stay equal for all
large stages, and what extra positional test
is then available.

[Standalone Lean proof](SoleUniformDifference.lean) ·
[review and exact scope](../reviews/sole-uniform-difference.md).
In §5 extend the two functions arbitrarily at zero to
obtain total functions on natural numbers. No orbit
starting at a positive index uses that value.
