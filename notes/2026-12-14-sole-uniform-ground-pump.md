# An effective ground cut, including equal growth

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-ground-pump-route.md) · ordinary proof, second part

For

    P x y=x (y x V₂ … V_d),      d≥3,

with **all** remaining slots arbitrary
there is a uniform reduction to finitely
many ground equations K. Given P and
the words one can compute the ceiling.
There is no normalization hypothesis.
In particular this step needs neither
of the two integers used in the [earlier
ground reduction](2026-12-14-sole-uniform-retain.md).
The unary step is separate.

## 1. Setup

Use [part one](2026-12-14-sole-uniform-lower.md)
and its notation. The positive restriction
and s,a remain fixed. On these allowed
terms compare two successive ceilings

    ≡  at H,       ≈  at H+1.

Only two free constants, E_{H+1} and
F_{H+1}, acquire rules. The congruences
admit finite common reducts. Write
i=N+δ≤H with N sufficiently large for
the tests below. Use T_i and the 2w
marks E_j,F_j of [ground replacement](2026-12-14-sole-uniform-ground-prune.md),
where w=h+2. A small representative
means an **≡** representative in T_i,
also when the comparison uses ≈.
Read smallness after lowering as
membership in T_{i−1} up to ≡.

Say an offset and type succeeds at
(i,H) if its mark is ≡ to a literal
J in T_i. Assume for now

    every success at (i−1,H) succeeds at (i,H).     (*)

The correspondence is by type and
offset i−j. We will show that for
any two terms with small representatives,

    equality under ≈ implies equality under ≡.      (P)

The reason (*) suffices is that we
will transfer crossings of the cut
at (i,H+1) down to (i−1,H). The
argument must include comparisons
which no longer involve the large
index. Those will use (P) itself with
smaller proofs.

## 2. Proofs on classes

Work on ≡ classes. A term and its
class will often have the same name.
An exposure is a literal J or a root
opening to J. It is defined on classes,
with unique child classes, since the
openings commute with parameter
reduction. At a newly activated K use
its H+1 opening to define its children.
This is well-defined since the K was
a free constant. Prefix removal also
acts on classes. Steps below are taken
with these conventions.

Use finite proofs of pairs of classes.

1. The same class on both sides.
2. Two exposed rigid roots with proofs
   on both pairs of children. Likewise
   two equal positive prefix counts with
   a proof on the stripped pair.
3. The same unary context f on two
   parameters, with a proof on those
   parameters. Include the intermediate
   contexts of [part one §4](2026-12-14-sole-uniform-lower.md#4-restoring-an-old-unary-presentation).
   Thus the path length k can be
   anything from 1 through d.

Rule 3 uses the **same f up to literal
choice of context**, not equality of f
on a particular argument. The two
starting classes may have other
representatives. Every proof gives ≈
by congruence. Conversely induct on
an actual common reduct for ≈.
At a common J use rule 2 on its child
reducts, allowing either actual root
to have been a newly opened K. A
surviving unary name gives rule 3.
A remaining constant or a stack gives
rule 1. Prefixes give the prefix case
of rule 2. This proves completeness.

Give rule 1 rank zero. Rule 2 adds
one to the largest child rank. Rule 3
adds k to the parameter rank. Thus at
a pair of **distinct classes**, one
left choice gives a proof of strictly
smaller rank. In rule 3 keep the
remaining context or take the parameter
proof at its end. If an equal pair is
met use rank zero thereafter. Consequently
any nonempty path of left choices from
distinct classes ends with a proof of
strictly smaller rank when the path
exists. We do not require this property
on arbitrary right choices.

## 3. The three assertions

Take B=2h+2. Take B′ from the middle
exclusion for plain syntax in [stack
lifting §3](2026-12-14-sole-uniform-lift.md#3-an-intermediate-range-that-cannot-be-crossed).
In (L) below allow each **pure** term
the larger bound B′. All nonpure terms
have bound B. Use N sufficiently large
for parts one and two at these fixed
bounds, including the enlarged bounds
of part one §4, for the tests of ground
replacement, and for separating distinct
marks as in [the count proof](2026-12-14-sole-uniform-advice.md#2-using-the-ground-answers).
A fixed further increase makes every
ordinary coordinate through B′+d(h+1)
below i−1−w. None depends on H.
All symbolic expressions below are plain
unless Y is indicated.

We prove by induction on rank the
following statements for any pair with
a proof of that rank. They hold with
either orientation of the pair.

* **L.** If the two classes are Φx,Φy,
  then Φ′x ≡ Φ′y.
* **M.** If one is Φx at bound B and
  the other has a small representative,
  then Φ′x has a representative in
  T_{i−1}. At a mark Φx against a
  **literal** small J representative
  we can require the new representative
  to be a literal J.
* **P.** Two classes with small
  representatives are the same.

Within one rank prove L, M, P in
that order. The rank zero assertions
are precisely (1),(2) and the last
observation of part one §1, and
reflexivity. The same arguments apply
whenever the classes agree. Consider
distinct classes below. All necessary
separations can use full equality.

## 4. Two symbolic representatives

Prove L. At two pure sides use
unchanged terms. For rule 2 their
exposures at H+1 are active at H and
have small children since all indices
are low. The smaller proofs give P on
both pairs. The same works for prefixes.
For rule 3 reach the parameters by k
left choices. All positions on the two
walks from the pure terms are small
by the bound B′+d(h+1), and the walks
exist already at H by the context.
Use P at smaller rank on the parameters
and restore f. Thus this use of P
does not require the present rank.

With a nonpure side, at a raw term the
opposing term must also be raw. Use
[the raw comparison](2026-12-14-sole-uniform-lift.md#4-comparing-two-raw-terms)
in full equality. The R₀ stack cases
would force literal identity, so we
have nonstack ends b on both sides
with equal prefix counts. Both roots
are active at H+1, since an inactive
K could equal only its own class.
Take dN left choices to the stripped
ends. These have plain expressions
at bound B and a proof of strictly
smaller rank. Use L there. Restore
the prefixes and the N−1 layers at
the shifted indices. These openings
are active at H, since lowering sends
an active F to an index at most H.
This proves L here independently of
the last proof rule.

At other roots under rule 2 take the
smaller proof or proofs. At an E
active at H+1 the shifted E is active
at H. The symbolic nonraw children
specialize literally at the respective
floors. A pure K facing a nonpure term
has maximum coordinate below the middle
range by stack lifting, so the larger
bound B′ on a pure child suffices.
If both sides are now pure use L as
already proved at smaller rank. This
handles prefixes as well.

At rule 3 for nonraw roots use the old
presentations f on each side. Each
k-step walk is available under ≡. Stop
at the first raw position on either
side, at k, or when both terms are
pure, whichever occurs first. This
is after at least one choice. Until
then the same bounds hold by the
middle exclusion at each position.
The terms at the stop are plain and
L at smaller rank gives equality after
shifting. This equality projects under
≡ to the shifted k-step endpoints,
since both shifted walks exist by
part one §4. That same lemma identifies
the two starting terms after shifting
as **the same** f′ on those shifted
endpoints. Hence the starting terms
agree. This proves L.

## 5. One symbolic representative

Prove M. Use the literal small J on
the second side when one is specified.
At a marked second representative
use L of the current rank against the
corresponding symbolic mark and stop.
Otherwise its exposure, when needed,
is already active at H with both
children small. An inert stop could
only agree with itself. At a pure x
or a stack the shifted term is small
anyway. At a prefix use M at smaller
rank on the stripped terms.

### A raw first term

This case gives a little more than M.
For R_c(v) put b=I(0,c,v) for c>0 and
b=v otherwise. The root is active at
H+1 since the classes differ. We claim
that in addition to the required small
literal J there is a small representative
after shifting for the terminal Y(b).
All first d positions down the shifted
left spine, **including** the position
at distance d, therefore have small
representatives. Indeed they are
the positions through the outer
A* layer on that rigid terminal.

For stack b the assertion follows
from part one §2. Otherwise follow the
dN choices to the stripped part of Φb.
The small side stays small since there
is no match with a mark at a proper
intermediate position by [ground
replacement §2](2026-12-14-sole-uniform-ground-prune.md#2-through-the-first-n-layers).
This uses the unmarked start chosen
on that side. Use the smaller rank
at the endpoint to invoke M there.
Restore the prefixes and layers 1
through N−2 on this new representative.
It supplies the required representative
for the shifted Y. The outer layer on
n₀ gives the literal J. A needed F
activation on the first side has
moved within H, exactly as for L.
If a raw pair already agrees under
≡ and the small side is unmarked
and exposes, the same stronger
conclusion follows from the identical
walk, using part one (2) directly on
the endpoint. No rank decrease is then
needed.

### Nonraw first term

At rule 2 use the actual exposures.
The new symbolic children stay at
bound B, since the root is nonpure.
The small side supplies two small
representatives. Apply M of smaller
rank on both sides and assemble J
after shifting, as required.

At rule 3 use f,k and the restoration
of part one §4. On the symbolic side
write x_s for the plain expression after
s left choices while available. On the
small side take the actual steps from
the chosen representative. Stop at the
first positive distance s≤k where

* s=k, or
* the small side meets a mark, or
* the symbolic side meets a raw term.

The walks at H exist by the old context
presentations. Before stopping, the small
side stays small. The symbolic side stays
plain with the usual bound B as long
as it stays nonpure. If it becomes pure
we can finish immediately. Indeed if
this happens before or at the stop, the
remaining short walk from that point
has only fixed low coordinates, also
after shifting. The shifted parameter
therefore has a small representative.
Applying f′ gives one for the starting
term. Every such f′ on a small argument
has a literal small J exposure. This
uses the unary bounds, also for an
arbitrary Q index. No cut is imposed
on Q or on diagonals of large minimum.

Assume then that x_s is nonpure.
Use the alternatives in the following
order.

1. At s=k the smaller rank and M
   give a small representative of the
   shifted parameter. Apply f′ as above.
2. At a mark on the small side, let
   m be its plain expression. Use L
   on x_s,m at smaller rank to obtain
   equality at the shifted position.
   Put r=k−s. By the short walk
   calculation of part one §4 there
   is a single extended expression z
   for L^r of the mark at the two floors.
   In particular at a raw mark this
   may need Y. The walk exists modulo
   ≡ at the original floor by the
   presentation f and at the new floor
   by the active mark and the same
   calculation. Here k>1 so f is a
   U context and f′=f. At the original
   floor f(Φz) belongs to the class of
   the small starting representative.
   At the shifted floor f(Φ′z) belongs
   to the class of Φ′x by projection
   from the shifted position s and
   restoration. Apply (2) with Y from
   part one to **f(z)**. It gives
   the required small representative,
   without requiring z to be small.
   If the original small representative
   was a literal J we can keep that
   property here. Use its two children
   and the old exposure of f(z). Apply
   extended (2) to the two exposed
   children, at a fixed enlarged bound,
   and assemble the shifted J. The
   context f has length >1, so this
   exposure consists of its preceding
   spine and one slot on the rigid
   parameter. It specializes literally.
3. At a raw position with the small
   side unmarked, apply the stronger
   raw conclusion above at that
   position. The remaining k−s≤d
   choices give a small representative
   of the shifted parameter. Restore
   f′ as before.

This finishes M, including its
requirement of a literal J. All calls
to the old comparison lemmas with
extended syntax use only fixed ordinary
bounds, since the walk has length at
most d and a U template on a rigid
parameter adds only small coordinates.

## 6. Retaining all small comparisons

Prove P at this rank. For distinct
classes of rigid terms with small
representatives we may assume each
has a literal small J presentation
under ≡. Indeed two marked representatives
would have to be the same constant by
separation. An inert representative
would force equal classes. Thus at
least one exposes with small children.
If its partner is a mark use M at the
present rank, taking that exposure as
the literal small J. We obtain a success
at (i−1,H). By (*) this gives the
required success at (i,H).

At rule 2 both exposures are now
available under ≡ with small child
representatives. The two smaller proofs
give P for the child pairs and hence
equality. At prefixes use the stripped
small representatives. At rule 3 we
need only the left children of these
two presentations. These have small
representatives and a proof of smaller
rank. Thus the left children agree
under ≡. Project for any remaining
steps to the parameters of f, possible
under ≡ itself. Congruence gives the
required equality. This completes
the induction.

## 7. Choosing the ceiling

There is no oracle for (*). Instead
choose an effective lower bound i₀
on i for all preceding tests and for
both inputs to be small, increasing
it by one for tests at i−1. Put

    H₀=i₀+2w+1.

For **each** H≥H₀ look at the sets of
successes at (i,H) as i runs from i₀
through H₀. They are subsets of the
same 2w types and offsets. By part one
§1, including its literal J assertion,
these sets decrease under inclusion.
There must be two consecutive equal
sets. Use the second i in that pair
for (*). By P the input comparison
at H+1 is already true at H whenever
it is true at H+1. This conclusion
holds for every H≥H₀, regardless of
which i worked. Every positive proof
in the positive restriction is finite
and therefore uses some finite ceiling.
Consequently H₀ suffices. The reverse
implication is by inclusion.

Take a,s by the [positive restriction](2026-12-14-sole-uniform-both.md#2-the-positive-restriction)
for the inputs. Its two directions
apply before choosing H₀. As in [the
box argument](2026-12-14-sole-uniform-advice.md#2-using-the-ground-answers),
the maximum of the input coordinates,
2h+2 and H₀+h+1 bounds K and Q indices
and stacks in forward reductions from
the inputs. Keep **all** K rules through
that bound, restoring the positive stops
there. The original comparison is decided
by this restriction if we can decide
it with all unary rules still present.
This proves the stated uniform reduction.

The [fixed-letter unary decision](2026-12-14-sole-uniform-per-letter.md)
now needs only its own count, at most
16(h+d+3), without any ground advice.
A uniform decision in this family still
requires handling the unary step. Can
the lowering argument work for the
two unary columns with arbitrary rigid
parameters? The [general one-letter
question](../research/questions/Q005.md)
remains **open**.
