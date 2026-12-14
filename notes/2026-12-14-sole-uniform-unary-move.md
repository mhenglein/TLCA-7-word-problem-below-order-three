# Retention for two growing unary columns

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-unary-pump-route.md) · ordinary proof, third part

Use [the separate ceiling](2026-12-14-sole-uniform-passive.md)
and [ranked proofs](2026-12-14-sole-uniform-unary-rank.md).
Recall that A is the ordinary system,
B(ℓ) has one additional family with
fixed separate ceiling ℓ. At any one
of these systems ≡ means equality at
ordinary ceiling H, ≈ at H+1.

## 1. What has to be counted

Use the bounds of part one. The ground
restriction is fixed. For i=N+δ≤H
call a type and offset successful
at (i,H) if its mark on z is ≡ to a
literal J in T_i **in A**. Use the
same z for all tests. We assume

    every success at (i−1,H) succeeds at (i,H).      (*)

This hypothesis concerns just 2w
questions. It refers to no B(ℓ).
If a mark on z has such a presentation,
it gives one at that index on **any**
small rigid argument in either system
by substitution in the ordinary proof.
No root test in a unary equation depends
on the syntax of its rigid parameter.

Use the following assertions about a
pair with a proof at the given rank
in A or B(ℓ), uniformly in ℓ. A small
representative is always one up to ≡.
Write Φ_r at N in this ambient system,
and Φ′_z at N−1 in A. The symbolic x,y
have no extra symbols other than the
ones for that single specialization.

* **L.** If the pair is Φ_r x,Φ_r y with
  x,y in O_{a+g}, then Φ′_z x ≡ Φ′_z y
  in A.
* **M.** If the pair is Φ_r x against
  a small representative, with x in O_a
  and r small, then Φ′_z x has a T_{i−1}
  representative under ≡ in A. If the
  small representative on the second
  side is a literal J, one can require
  a literal J after shifting.
* **P.** If both classes have small
  representatives, then they are equal.

Prove these in order L,M,P at each rank,
using all three at strictly smaller
ranks. The proofs are symmetric in the
two sides. At equal classes use part
one §§3–4 and reflexivity. This covers
rank zero.

## 2. L by smaller-rank retention

Apply (R) in part two at rank n.
The two symbolic terms x,y now have a
proof at rank at most n in B(H+1−N).
They are small in that system, **with
no ordinary mark at the root**. Even
a W or R here belongs to the extra
syntax. The ordinary level bound a+g
is below i−w. In case the classes
already agree in this system at H,
there is nothing further to prove
there.

At distinct classes a proof at these
representatives has strictly smaller
proofs as follows.

* At a J node both exposures are already
  available at H, with small children.
  This includes an active extra W.
  At prefixes the stripped terms are
  small, and at a passive raw node
  both raw children are small by
  part one §1. Use P at smaller ranks
  on the required children and restore
  the root by equality at H.
* At rule 3 neither initial root can
  have a free ordinary unary presentation
  at H. Such a name would be literal
  with index >H, impossible on x,y.
  Thus there are J exposures available
  at H with small children. The smaller
  left proof gives equality of left
  children by P. Restore the root by
  the back implication in part two §1.

A matching inert head at the fixed
extra ceiling, or a bare value h_c,
cannot give distinct classes in a
proof. We have obtained equality of
x,y at ordinary ceiling H. Specialize
at N−1 on z. This respects that
ceiling since

    (N−1)+(H+1−N)=H.

This proves L. It is important that
P was needed only at **smaller** ranks,
but also in a system that might differ
from the original one.

## 3. A matching mark

Suppose a pair has a proof of rank
at most n, with representatives Φ_r x
and a marked term on s. Here x is
rigid in O_{a+g} and r,s are small.
Write m for the mark in symbolic form,
W_c or R_c(n₀), c=j−N. Then

    Φ′_z x ≡ Φ′_z m.                                  (3)

Indeed by [part one §3](2026-12-14-sole-uniform-passive.md#recovering-a-marked-parameter)
the two left paths of the same positive
length reach r and s. From distinct
classes this gives a strictly smaller
proof, hence r ≡ s by P. From equal
classes project to get that equality
directly. Replace s by r at the mark,
a change within the class at H, and
apply L. Equation (3) follows. In
particular we did not substitute
parameters using equality only at H+1.

## 4. Moving one presentation

We prove M. The second representative
is chosen to be the given literal J
when that is required. At a marked
second representative apply (3).
The resulting mark in T_{i−1} suffices.
Assume henceforth that the second
representative is unmarked.

A pure x uses its own shifted term.
If a literal J is required it has
a small exposure, since ordinary
levels are bounded by a. A high value
h_c is already small. At an ordinary
prefix use the smaller proof and M
on the stripped pair. No bare ambient
high value can match an ordinary
prefix. For the remaining rigid cases
a second representative that is inert
or has a passive raw child cannot
match an ordinary exposure. An ordinary
unary name inactive at H would have
index >H and could not itself give
a small representative on that side.
The first side has no passive root.
Thus for distinct classes the needed
J exposures exist, with small children
on the second side.

### Ordinary names with small symbolic indices

At an ordinary S,Q,Z, take the left
choice to the parameter. The smaller
proof and M give a small shifted
parameter. Restore the same name.
It is below the boundary, hence also
gives a small J by its exposure.

At an ordinary U_m with 2g<m≤a take
d choices all the way to the parameter.
On the small side we cannot meet a mark
at a proper position by [the short
tests used in pruning](2026-12-14-sole-uniform-prune.md#2-transport-for-a-symbolic-term).
More explicitly, Z of large index
cannot match one of the first d−1
positions. An intervening marked U
would put Z(m,−) opposite one of
those positions of the marked U.
At the last position matching Z
indices would have to agree by their
witnessed lengths, since m−2>g.
These exclusions are valid by the
collapse in part one. So a small
parameter on the second side is
available at the end. Use M at
smaller rank and restore U. We also
obtain small shifted representatives
at **all d intermediate and final
positions**. Use the spine on the
new parameter representative. If the
two initial classes for this argument
agree, follow the same choices and use
part one §4 on the parameter instead.

### A node proof

At an ordinary J, W or an ordinary
U_m with m≤2g the exposed symbolic
children are in O_a. They specialize
literally and any W activation stays
available at the shifted floor. Apply
M on each smaller child proof and
assemble J.

At T use the S opening on z directly.
At R_c(v) use the same calculation
as [part one §4](2026-12-14-sole-uniform-passive.md#4-changing-a-small-presentation-at-fixed-h).
If c=0 with stack, high value or pure
nonstack operand we have a literal
small J after shifting. Otherwise
the right delay has a nonpure rigid
end under at most a prefixes. The
symbolic rigid part belongs to O_a.
For c>0 this is the whole I expression.
The right proof is strictly smaller
and all dN left choices in the delay
stay against small terms until reaching
that rigid part. Indeed the [right-delay
exclusion](2026-12-14-sole-uniform-prune.md#1-keeping-a-path-through-a-right-delay)
applies in the ambient system by part
one §2, also at the initial position
on the right. Along these choices the
rank does not increase. Use M on the
resulting smaller proof, restore the
prefixes and build the J with the
shorter delay on z. This proves the
required literal version.

### A common unary context

The remaining case is rule 3 with a
presentation f on parameters up to ≡.
It has a path of q choices at H+1.
A free unary root at H cannot agree
**at H** with the unmarked small J
exposure on the second side. At an
active U the final Z, if present, is
active too since we bound the two
indices together. A proper residual
of an active U at H+1 always has
active steps at H except possibly
the last Z when the original index
was H+1. We address this exception
explicitly below.

On the first side follow the symbolic
path from x up to a raw position or
the parameter, using the projections
at H+1. All symbolic positions thus
visited lie in O_{a+g} by the left
bound and the W first product. If
the ordinary presentation uses an
intermediate residual from index H+1
with last Z free at H, **do not**
infer that its whole path is active
at H. Only the endpoint as a class
at H is needed to start the argument.

**A raw position before the parameter.**
By part two §2 this is necessarily
the last position, the actual parameter
of the first f is r modulo ≡, and
the index m is at least N−1. The
index conclusion uses only the full
observations. In the possible residual
exception m=H+1 it holds anyway.
The presentation f is S_m, Z(m,−),
U_m or one of its residuals.

Read the symbolic x at floor N−1,
adding one to its offsets, and form
the symbolic expression for f on
the large argument at that floor.
Explicitly use T_{m−N+1}, R_{m−N+1}(n₀),
W_{m−N+1}, or the indicated residual
of the W **body**. The body is a
literal template on h_{m−N+1}. For a
proper residual there is no need to
open W or the last Z at H to write
this expression. In particular an
inactive last Z is harmless. Denote
the resulting expression by e.
Its ordinary levels are bounded by g.

Use part one (1) on the first old
identity with f and specialize at
N−2 on z. We get

    Φ′_z x ≡ the specialization of e at N−2 on z.

On the second side the original
presentation by f on some s is the
specialization of e at N−1 on s.
It has the original small representative.
Apply part one §4 to this presentation,
including its literal J clause.
It gives the required small shifted
representative. There was no assumption
on s. This handles the entire case,
including the residual exception.

**No raw position before the parameter.**
By the first two tests of part two §2
the endpoint x_q is nonpure and
m≤M+5g+2. All steps of f are therefore
active at H. Symbolic choices before
the endpoint are active also at H
when specialized, since the presentation
exists up to ≡ and every corresponding
f position has a J exposure at H.
At the shifted floor they remain
active. The old identity of the first
side with f, by part one (1) at the
larger bound G, gives

    Φ′_z x ≡ f(Φ′_z x_q).

The required ordinary bound is fixed.
The parameter here has symbolic
ordinary levels through a+g and each
level added by f is at most m+g
or g.

On both sides follow the paths until
the first positive distance l≤q at
which one of the following happens.

1. The parameter is reached, l=q.
2. The small side meets a mark.
3. The symbolic side meets an ordinary
   U_t with t>2g.

Until this stop the small side retains
small terms. The symbolic side stays
in O_a. In fact the ordinary names
other than U take one left choice
to their parameter, a W uses only
small ordinary levels, and a U through
2g adds only levels through 3g.
We started this remaining case with
J, W, an ordinary U through 2g, or
a raw root. The raw root was already
covered in the preceding case.

At l=q use M on the endpoint at smaller
rank to get a small representative
after shifting. Apply f, an unmarked
context at this bounded index, to get
a literal small J representative.
If only condition 3 occurs, apply
the stronger U conclusion above at
that position with unmarked opponent.
The remaining q−l≤d left choices
on the shifted side then give a
small parameter representative, and
we again apply f.

At condition 2 with l<q use (3) on
the two positions. The needed rank
is smaller, and the parameters r
and that of the mark are small.
The mark cannot be Z, since that
would force a raw term before the
endpoint. Thus the shifted term at
that position agrees with a shifted
U mark on z. Write j for its original
index and s for its original parameter.
Use the symbolic expression u for the
q−l choices into W_{j−N}. There are
at most d−1 such choices, so this
expression ends no further than the
raw first product. It specializes
literally. Projection from the shifted
position gives

    Φ′_z x_q ≡ Φ′_z u.

On the original small side f(Φ_s u)
is ≡ to the starting term by the
parameter path. Apply part one §4 to
the symbolic expression f(u) on s.
Its ordinary levels are through 6G
by the bound on m. It has the original
small representative, so its shifted
version on z has the desired small
representative, literal J when required.
The two displayed identities finish
this case and M.

## 5. Retaining the comparison

Prove P. Take two small representatives
of distinct classes.

At a matching pair of J exposures
that are both available at H with
small children at that ceiling,
use P at smaller rank on the child
pairs under rule 2. Under rule 3
use just P on the left pair at
smaller rank and the back implication.
Reassembly in rule 2 uses the
availability of both exposures at H.
At an ordinary prefix pair or passive
raw pair, their respective children
are small and the smaller proofs
give the conclusion directly. Inert
heads and bare high values cannot
give distinct classes in these cases.
A free ordinary unary presentation
at H cannot agree with a small
representative. These alternatives
take care of all unmarked pairs.

If both representatives are marks,
the [short tests](2026-12-14-sole-uniform-recognize.md#3-two-short-tests)
force the same type and index by the
collapse of part one. Take one or d
left choices to the actual parameters.
Both have small representatives.
Use P at strictly smaller rank and
restore the same label. This argument
does not require smallness along the
inside of the spine.

If just one is a mark the other must
be a J or expose to a J at H, with
small children. Apply M of this rank
to the symbolic form of the mark
against that literal small J. The
parameter of the mark is small.
This gives a success in A at
(i−1,H). By (*) we have the success
at (i,H). As in §1, substitute
the actual small argument into the
latter proof. Now both representatives
have literal small J presentations
at H. Apply the first case above.
This proves P and completes the
induction simultaneously in A and
all B(ℓ).

## 6. Getting the inclusion

Choose i₀ effectively so that both
inputs are small and all the bounds
of part one and the finite Q test of
part two hold for i≥i₀, including the
uses with the floor decreased. Put

    H₀=i₀+2w+1.

For each H≥H₀ take the sets of
successes in A at (i,H) for
i₀≤i≤H₀. These sets decrease under
inclusion by part one §4, applied
to the symbolic mark on z with its
given literal J. There are just 2w
types and offsets. Two consecutive
sets are equal. Use the second cut
for (*). P now gives retention for
the two inputs in A from H+1 to H
because every ≈ comparison there
has a ranked proof. Neither the
cut nor any of the success sets is
needed by the algorithm.

Every comparison with all ordinary
equations uses a finite proof and so
holds at some finite ceiling. Iterate
the preceding implication down to H₀.
Inclusion of equations gives the
converse. Thus an **effective** finite
unary ceiling suffices for the given
ground restriction and inputs.

[Conclusion and limits](2026-12-14-sole-uniform-decision.md).
