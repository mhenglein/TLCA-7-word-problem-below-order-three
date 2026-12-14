# One cut for both kinds of growth

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 3](2026-12-14-sole-uniform-layer-ceiling.md) · ordinary argument, part 4

We prove (3) and (4) of part 3 for
the same i,H, without knowing any of
the answers in S(i,H). All projections
and ranks are as in [part 1](2026-12-14-sole-uniform-layer-values.md)
and [part 3](2026-12-14-sole-uniform-layer-ceiling.md).

## 1. The induction

Assume for now that

    S(i−1,H) ⊆ S(i,H).                                   (*)

For every rank n prove the following
statements in both specializations
and all ambient systems. Use Φ at N
and Φ′ at N−1 as in part 3. Here
symbolic terms have **all ordinary
levels through b**, hence belong to
D_b. There is no bound on their
special indices. Each statement
starts with a proof of rank at most n.

* **L.** On Φs and Φt we get Φ′s ≡ Φ′t
  in the ordinary system.
* **M.** On Φs against a class with
  a small representative we get a
  T_{i−1} representative for Φ′s
  modulo ≡ in the ordinary system.
  Require r small in U.
* **P.** Two classes with small
  representatives are the same.

Use L, M, P in that order at each
rank. The rank-zero proofs do not
use (*). In particular they also
apply to proving (3).

## 2. The two symbolic sides

For L use the rank transfer of
part 3 §2. The resulting proof has
rank at most n and its representatives
s,t in the new separate system have
ordinary levels at most b. They are
small and neither root is marked.

If these classes are equal we are
done in that system. Otherwise at
a J rule their exposures are already
active at H with small children.
This uses part 1 §4 and the unchanged
separate ceiling. Apply P at smaller
rank to each child pair and rebuild
at H. At the B rule X and Y of s,t
are small and give the same classes
as the two pairs of premises. Use
P at smaller rank and congruence.
This works also at an inactive B.
At prefixes and separate R use P
on the corresponding smaller proofs.

We have obtained s ≡ t there.
Specialize on z in U, at floor N−1
in either case. The ceiling identity
in part 3 §3 gives L. For n=0 only
the equal-class case occurs.

## 3. Meeting a mark

Suppose Φs meets a small mark in a
proof of rank at most n. In U let r
be small. The mark must correspond
to the chosen specialization. Indeed
its high argument is X or Y and
has level j>N>b. At a list image
in G both arguments have level zero.
In U its last argument F is rigid,
so cannot be either a positive level
or n₀ as required. At other roots the
high argument cannot be exceptional
since those results are rigid. Thus
by the table of [part 2](2026-12-14-sole-uniform-layer-reflect.md)
it must come from a special value
h_{j−N}. This proves the assertion
also when s is a J.

In U the mark parameter u therefore
agrees with r at H. In fact X or Y
and stripping give a strictly smaller
proof when n>0. Both parameters are
small, so P of smaller rank applies.
At n=0 use projection of equal
classes. Hence in all cases the mark
on the second side is ≡ to Φm for
the symbolic mark m of this type and
offset. Apply L at the current rank.
It gives

    Φ′s ≡ Φ′m.

In particular M holds here. This
step has not used P at rank n.

## 4. A small representative

Prove M by induction on the symbolic
size of s within the present rank.
Use §3 at a marked opponent. A pure s
is already small after the shift. At
h_c the opposed small value forces
N+c≤i, so N−1+c≤i−1. At a positive
ordinary prefix take the stripped pair
and restore its count ≤b.

At a list image the opposing representative
supplies a small representative at
the end of the Y choices of part 2 §3,
preceded by F in U. None of these
choices needs an opening on the small
side. Use M on the symbolic operand
and rebuild the list at N−1. The
added ordinary levels are at most
N−2, using z in U. This gives the
required representative. The same
argument works at a J(R(v),w) with
exceptional E. Recover v by E and
the indicated Y choices, and w by F.
Use M on each and rebuild the entire
J with the shifted list image.

At a literal symbolic B use X,Y
and M on the smaller expressions.
Reassemble B. We need only a small
representative here, which can still
be a B.

There remains a nonpure literal J
without exceptional E. Its opponent
is unmarked. For equal classes take
the actual J exposures at H. The
opponent cannot be inert and supplies
small children by part 1 §4. Use M
on the two literal subterms of s
and rebuild J. The same applies in
a J proof for distinct classes since
the unmarked small opponent already
exposes at H and the proof gives
the child comparisons.

In a B proof take X,Y of Φs.
They are the images of symbolic
subterms x,y or the fixed n₀, which
is small. The proof on each against
a small representative is smaller.
Use M. The B presentation of Φs
holds at H. As in part 3 §2 use
fixed reflection on

    Φs ≡ B(Φx,Φy)

and specialize at N−1 to obtain
Φ′s ≡ B(Φ′x,Φ′y). The two new
representatives therefore suffice.
This completes M. At rank zero
all uses on strict subexpressions
are justified by the size induction,
including the case of a list image.

## 5. A literal J at the boundary

Suppose a small mark meets a literal
small J at a J proof of rank n, or
the two are equal classes. Then its
type and offset belong to S(i−1,H).

Use the specialization for this mark
on its actual parameter. Its opening
is the image of the symbolic opening
on a special value and n₀. That
symbolic expression has ordinary
levels through h by part 1 §4,
including the two literal children
of its J. Apply M to those children
using the two smaller proofs against
the given J children, or rank zero
on both for equal classes. Reassemble
a literal J in T_{i−1} modulo ≡.
The shifted mark opens to the
shifted expression since j−1≤H.
This is precisely the required success
on z in U and without a parameter
in G.

At rank zero apply this result to
each successful test at i using
the ordinary system. This proves

    S(i,H) ⊆ S(i−1,H)

unconditionally. No positive-rank
case, or instance of (*), has been
used for that inclusion.

## 6. Retention

Prove P at the current rank. For
equal classes there is nothing to
prove. At any B proof the X,Y
comparisons have small representatives
and smaller proofs. P there restores
the common B presentation at H.
Use the corresponding argument at
ordinary prefixes and ambient R.

At a J proof take the chosen small
representatives. Two marks can agree
only at the same type and index by
X,Y and the root sorts and counts.
The smaller proofs on the arguments
give P and the same B at H. If just
one is marked the other already
exposes at H with small children.
Use that literal J in §5. Now (*)
gives success at i. Substitute the
actual small parameter into the
ordinary witness when applicable.
Thus both sides have literal small
J representatives at H. This is
also true at two unmarked representatives.
Use P of smaller rank on the two
child comparisons and reassemble
the starting classes at H.

These arguments complete the induction
and prove (4). The only use of (*)
was at a positive-rank J proof with
one mark.

## 7. Computing the bound

Let m bound the ordinary levels in both
evaluated words. Put

    i₀=max(m, b+h+9+δ),
    H₀=i₀+4w+1.

For any H≥H₀ consider the sets S(i,H)
for i₀≤i≤H₀. These decrease under
inclusion by (3). They are subsets
of the same 4w type and offset pairs.
At least one consecutive pair must
be equal. Use the second i of such
a pair in (4). The inputs belong to
T_i. Hence any proof of their equality
at H+1 gives equality at H. This is
true for **every** H≥H₀, regardless
of the pair used.

Every equality of the full system
uses finite reductions, so it holds
at some finite ceiling. Descending
to H₀ proves equality there. The
converse follows by inclusion.
The algorithm never queries S.
By part 1 §4 a common reduct at
that ceiling uses only levels through
H₀+h throughout the two reductions.

The remaining issue is that a B
has two arbitrary operands, even
at fixed levels. The [finite
translation](2026-12-14-sole-uniform-layer-finite.md)
settles that point.
