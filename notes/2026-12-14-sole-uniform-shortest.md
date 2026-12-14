# A shortest path replaces tests on returns

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · local base `b86187bc93dd0c5f6438cd7bf1b45c09112d83fa` · ordinary proof for review

The [plan for nested arguments](2026-12-14-sole-uniform-nested-route.md)
proposes repeating a test on the lengths at every vertex of
a path to a higher unary index. A different argument works
whenever a single rule symbol controls escape at a stage.
It allows arbitrary returns and changes of parameter.

## 1. Hypotheses

Use a first-order system of rigid values with deterministic
exposures as in [the finite lemma](2026-12-14-sole-uniform-projection.md).
There may now be infinitely many rules. Active ground and
unary names each expose a J in one step. Allow projection
to either child of an exposed J or removal of a nonstack
prefix. These directions preserve equality and applicability
on equal pairs by common reducts. No step tests a parameter
for equality. A parameter of an active unary name is projected
by taking its left child. The argument also works for a
longer sequence of child projections to that parameter.
Use only actual exposed child and stripping steps in paths.

For stages k≥b choose one distinct root symbol Z_k per stage.
This can be a unary name on a rigid argument or a constant.
Call the assigned symbols of higher stages *later*. Use
increasing sets T_k given by allowed syntax over the same
sorts, closed under subterms. Require the following.

1. At T_k any projection except at the assigned or later
   roots stays in T_k. The same statement at k+1 implies
   in particular that the assigned root at k preserves
   T_{k+1}. A term in T_k may contain later roots.
2. Fix a later index e=e(k) such that no term in T_k
   has root Z_e. The opening of Z_k on a fresh inert
   hole, or on no argument for a constant, has a path
   to a Z_e root without a later root before the endpoint.
   Count from Z_k itself. Use the active rules through
   k for these projections. The path may revisit Z_k.
   It cannot enter the inert hole. When this is a unary
   stage assume either that Z_k occurs as a root in T_k,
   or simply omit the vacuous separation assertion.

The occurrence in condition 2 need only be reachable by
projections. For instance a displayed literal in an opening
works if the path down to it avoids later roots. No
effectiveness in searching for the shortest path will be
needed for separation. The cut used for a decision must
of course be specified effectively.

## 2. A path of the same length for every parameter

Choose a shortest path of condition 2, length n>0.
It takes the same n steps on every Z_k in T_k. Until
reaching a hole, projections on contexts commute with
substitution. The endpoint is a whole Z_e application,
possibly on a parameter containing holes. Substitution
does not change the root there.

**Lower bound.** No term in T_k has a shorter path
to Z_e avoiding all later roots before the end. Moreover
every length-n such path from T_k must start at Z_k.

Suppose a shorter one exists. Choose one of minimum
length over all starts in T_k. By condition 1 and
absence of the endpoint root in T_k, a path must
encounter Z_k before its end. Its first such start
is still in T_k. If that is a proper suffix it gives
a shorter example. Thus it starts at Z_k. At a unary
stage follow the resulting path formally on the
inert hole. If the path enters the original argument,
that argument is a subterm in T_k and the remaining
suffix is a shorter example. This also rules out
entering it at the very last position. Otherwise
the full path is a shorter formal path. At a constant
stage it is already formal. Both contradict minimality.
The assertion at length n follows by taking the first
Z_k in exactly the same way.

## 3. Descent

Work first with the assigned rules above an arbitrary
finite ceiling omitted. The assigned names above the
ceiling match only their own symbols. Descend, assuming
separation at all later stages. We prove

    Z_k(r) ≈ t in T_k    implies    t has root Z_k,

with the analogous assertion for a constant. Use the
ceiling congruence throughout. For each allowed start
take the chosen formal path, and carry equality from t
along it **without replacing any matching term**.
All positions on both sides stay in T_{k+1} up to and
including the endpoint. Indeed initially both are in
T_k. If a match has a later root Z_l before the end,
both current terms are in T_{k+1}⊆T_l. Separation at l
would force the same later root on the chosen path,
contrary to condition 2. Thus both are below stage k+1
at their roots, so both projections preserve T_{k+1}.

At the endpoint separation at e forces the other side
to have root Z_e too. We have obtained a length-n path
from t∈T_k without any earlier later root. By §2 this
forces the assigned root Z_k on t. No comparison of
return parameters occurred. Each finite equality proof
survives at some ceiling, so the conclusion holds
without a ceiling.

For the original unary rules opening to J with the
parameter on the left, equal roots force equal
parameters. When making separated unary roots free
use induction on a common reduct, taking the parameter
if the root survives and the exposed left child
otherwise. For constants use literal equality.
Thus the earlier rule deletion arguments apply.

## 4. How to use this result

For [the second pure comb](2026-12-14-sole-uniform-second-comb.md)
the sets in §7 satisfy condition 1. Use e=m+ρ.
The route of §6 gives condition 2, since every proper
intermediate Z index is <m. All tests on equality
at the internal vertices can be omitted. In particular
the proof need not require an eventual bound on a
prefix count. The same simplification applies to
earlier single-symbol Z descents with the stated
closure and reachable copy. The older offset arguments
remain separate proofs.

For a single assigned constant there is no hole, so
even the substitution argument disappears. This
covers the two ordered stages of [C142](../research/claims/C142.md)
whenever the specified target is absent. This lemma
uses closure in the **next** set for every move from
a current-stage match. [C143](../research/claims/C143.md)
allows more general step data.

If two different symbols must be assigned at once, a
minimum over both only identifies a nearest source.
A different assigned source could have a strictly
longer path to every available endpoint. No general
simultaneous conclusion is claimed here.

## 5. A changed parameter on a return

Let p range over rigid terms including an inert constant a.
Give each Z_k the rule

    Z_k(p) → J(p,Z_k(Z_{k+1}(p))).

Allow labels through k in T_k. The path right then left
reaches Z_{k+1}(p). On the middle vertex it has returned
to Z_k on a different parameter. At p=a this vertex is
unequal to Z_k(a) by left projection, since Z_{k+1}(a)
cannot equal an inert a. Thus the return premise of C143
fails on this walk. The shortest-path argument gives
separation anyway. The interior lies in T_{k+1}.

At a fixed initial stage make **every** assigned symbol
present there with index at least that stage free together.
Each one is separated there by nesting. Now all projections
used in deletion preserve the initial set.

[Lean calculation](SoleUniformShortest.lean) ·
[mathematical and source review](../reviews/sole-uniform-shortest.md).
The numerical labels and hypothesis checks for each
application remain ordinary arguments.
