# A uniform ground bound with arbitrary intervening slots

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 3](2026-12-14-sole-uniform-spaced-ground-lower.md) · ordinary proof, part 4

Under the [assumptions of part 1](2026-12-14-sole-uniform-spaced-products.md)
the following result reduces the
full comparison to finitely many
ground equations, leaving all
unary rules. We give the induction
to specify where the [first-x
argument](2026-12-14-sole-uniform-ground-pump.md)
changes. In particular Q indices
are now part of smallness.

## 1. Proofs and questions

Use part 3 with ≡ at H and ≈ at
H+1. On classes for ≡ use the
following finite proofs.

* Identity has rank zero.
* A J comparison uses both pairs
  of children available at H+1
  and adds one to the maximum
  premise rank. At equal positive
  prefix counts use the stripped
  pair with the same charge.
* At two presentations by the
  same unary context f from part 3
  §4 use its parameters and add k,
  the length to them.

These proofs give exactly ≈ by
congruence and induction on a
common reduct. The new exposures
are well defined since they were
free constants. On a nonempty
left walk from distinct classes
the comparison has strictly
smaller rank, using the remaining
context or the parameter proof.
Identity continues with rank zero.

Let S(i,H) be the set of type and
offset pairs for marks E_j,G_j,
i−w<j≤i, with a literal small J
representative modulo ≡. Use
offset i−j. By part 3 (2) including
the literal J assertion,

    S(i,H) ⊆ S(i−1,H).

Assume the opposite inclusion too.
We use the following three statements
on any comparison of rank at most n,
in this order by induction on n.

1. On two plain images Φx,Φy
   the shifted terms agree under ≡.
   Use B=2h+4 for nonpure terms
   and the enlarged B′ of part 2
   for pure ones.
2. On one plain image at B against
   a small representative, the
   shifted image has a T_{i−1}
   representative modulo ≡. Require
   a literal J when the small term
   was a literal J and the image
   was a mark.
3. Two classes with small
   representatives are identical.

At identical classes use part 3
and reflexivity. Consider distinct
classes. All numerical and run
tests may use ≈ for necessary
conditions, with the same bounds
as for ≡.

## 2. Two images

When both are pure the terms
do not change. At a node use
statement 3 at smaller rank on
the children, small since B′+h+1
is below i−w. At a context f
take k left choices at H to the
parameters. Every intermediate
term has ordinary bound through
B′+d(h+1). Apply statement 3 at
smaller rank on the parameters
and restore f.

Otherwise at a raw root the other
is raw by part 2. At ≈ the ends
b=I_c(v) from part 3 agree by F.
Stack ends force identical roots.
At nonstack ends the counts agree,
and dN left steps to their stripped
parts give a smaller proof.
Apply statement 1 there and
rebuild the N−1 layers as in
part 3. A G activation needed
at H+1 goes down to H.

At remaining nodes use statement
1 on the children and their
literal specialization. An E
activation needed at H+1 also
goes down to H. Part 2 keeps
the ordinary bounds in force.

At f start on the two plain
expressions. Follow L until
the first of k choices completed,
both sides pure, or a raw position
on either side. The stop is at
positive distance. Part 2 gives
the same bounds until the stop,
so statement 1 at smaller rank
gives equality at the shifted
positions. The two original
presentations have the **same**
shifted context by part 3 (3).
Their shifted walks at H therefore
continue to the parameters.
Projecting the equality through
the remaining steps equates those
parameters and proves statement 1.

## 3. One image

Use a specified small J if that
case is required. At a marked
opponent use statement 1 of this
rank against the plain mark. At
a pure first term or stack the
shifted term is already small
at i−1. Prefixes use the induction
on stripped terms.

For a raw term against an unmarked
small term we obtain a literal
small J after shifting and small
representatives through the first
d left choices. At a stack end
use the actual F path and the
small stack observation bound,
then rebuild as in part 3 (2).
At a nonstack end use dN left
steps. All opposing positions
stay small as no proper position
can meet a mark by part 3 §1.
The endpoint gives a smaller
comparison, so use statement 2
there and rebuild. This reasoning
also gives the strengthened
conclusion when needed on an
intermediate comparison of equal
classes, by part 3 (2).

At a nonraw J proof use statement
2 at smaller rank on the exposed
children. The small side gives
small children since it is
unmarked. The nonpure side
preserves B. Rebuild a literal J.

It remains to consider a nonraw
term with an f proof. Use the
shifted f′ of part 3 (3).
If f=Q_t then t≤i by F twice
on the opposing small class,
using its old f presentation.
The gap for t in part 3 therefore
gives index through i−1 at f′.
All the other contexts act on a
T_{i−1} parameter with results
and literal exposures in T_{i−1}.
Here Q also does so by the exact
positive mixed bound in part 1.

Follow L at H to the first positive
distance s≤k at which s=k, the
small side meets a mark or the
symbolic side reaches a raw term.
If the symbolic side becomes pure,
complete the walk using the fixed
low bounds as in §2. This gives
a small shifted parameter, so
restore f′ with a literal J
exposure. Otherwise all symbolic
expressions before and at the
stop are plain at bound B and
the small side remains small.
At s=k use statement 2 at smaller
rank and restore f′. At a raw
term with unmarked opponent the
strengthening above at smaller
rank gives small representatives
through d more choices after
shifting. Again restore f′.

Finally suppose s<k and the
small side has reached a mark.
Statement 1 at smaller rank
identifies the shifted position
with the shifted mark. Take k−s
further choices from the mark
using the extended z of part 3 §4.
The original expression f(Φz)
agrees with the small representative
under ≡. The shifted f(Φ′z) agrees
with the shifted image, by the
remaining projections and (3).
Here k>1, so f is a U or its
residual and f′=f. Apply part 3 (2)
to f(z). For a literal J requirement
take the two children of its
exposure against the given small
J, use (2) on each child and
reassemble the shifted J. The
ordinary bounds needed for this
use are fixed by part 3 §4.
This proves statement 2.

## 4. Retention and cutoff

For statement 3 the two small
representatives cannot both be
marks. E_j shows n_j immediately
by F, G_j shows n₀ after j
choices with all intermediate
children rigid. Thus different
marks are separated at ≈. For
rigid terms at least one small
representative now supplies a
literal small J at H. Against
a mark, statement 2 of this rank
on that mark gives success at
i−1. The assumed inclusion gives
success at i. Thus both classes
have literal small J representatives.

At a J proof use statement 3
at smaller rank on both pairs
of children and rebuild at H.
At f use just the left children.
Their equality at H implies
equality of the parameters by
the remaining k−1 choices at H.
Restore f. At positive prefixes
take the stripped pair as usual.
This completes the induction.

Choose i₀ large enough for the
inputs and all lower bounds of
parts 2–4, also at i−1. All tests
were on fixed bounds. First
obtain B′ for B. Allow the short
walk increases through B′+d(h+1).
For part 3 use also its enlarged
bounds and their own part 2
tests. They never invoke a further
short-context restoration.
Take

    H₀ = i₀+2w+1.

At every H≥H₀ the 2w possible
successes cannot strictly decrease
all the way from i₀ to H₀.
Use an equal adjacent pair there.
Statement 3 implies that a proof
for the inputs at H+1 gives one
at H. Every full equality fits
a finite H. Thus H₀ suffices
without finding a single success.
The abstract rank and finite
interval argument is the same
as in [the earlier checked portion](SoleUniformGroundPump.lean).

By part 1 all forward openings
from the inputs now use measured
indices through H₀+h+1. Fix
this bound and the corresponding
ground rules for the unary pass.
This is a ground reduction only.
