# Two families of boundary rules

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [presentation](2026-12-14-sole-uniform-exits-system.md) · ordinary proof, part 4

Apply this argument separately
to the [ground](2026-12-14-sole-uniform-exits-ground.md)
and [unary](2026-12-14-sole-uniform-exits-unary.md)
pass. In each call denote the two
families by X_n,Y_n. Use

    a b
    c d

for the four offsets, in source
row and destination column order.
Here d denotes a matrix entry only.
Allow −∞, indicating no return
above B. It absorbs addition.
Every finite offset has absolute
value at most W.

The result of this part is a
computable restriction except
possibly when

    a>0,     d>0,     b,c finite,     a+d=b+c.          (1)

In particular **equal positive
diagonal entries alone** do not
prevent this restriction.

## 1. Syntax before one rule is used

Use finite ceilings or allow one or
both families in full. Given a rule Z
to delete, form the set of names
reachable from either input by
following active calls, with **no
outgoing calls from Z**. Include Z
itself if needed, still without
its outgoing calls. Call the syntax
over this set old. Each projection
on old syntax stays old unless its
starting root is Z. Indeed the
openings preserve the set. Edits for
literal paths and ground roots use
only unmarked rules or fixed low
rules. These edits also preserve
the set, being further calls
already allowed in its construction.
Only high rules will be deleted.

Suppose an inactive boundary name
D lies outside the old set and can
be reached by actual projection
steps from Z on a fresh parameter
or from the constant Z. Then one
can delete Z for the input comparison.

This is [the private symbol proof](2026-12-14-sole-uniform-jumps-cut.md#1-a-private-symbol-at-one-ceiling)
using old terms in place of terms
without D. For clarity, the shortest
projection length n from the formal
Z is positive. Its path works with
any parameter by substitution. A
shortest path of length less than
n from any old term must start at
Z since projections elsewhere stay
old. Entering the original parameter
would give a shorter example from
an old term. Otherwise one has a
shorter formal path. Thus n is a
minimum among old starts, and its
only possible starts have root Z.
Since distance to the inactive
symbol D is invariant under equality,
any old comparison involving a Z
root must have Z on both sides.
Induct on a common reduct as in
the private symbol proof, using
the parameter path at two unary Z
roots. The other root exposures
in this induction are on old terms
and give old children. It does not
matter if a rule outside the old
set could introduce D without
passing through Z.

## 2. Low names

Take

    N = J₀ + 10B + I,

where I is the maximum of zero
and all numerical subscripts in
the two inputs of this pass. For
the unary pass also include the
subscripts in the finite retained
ground definitions after the root
edits.

In either pass a call path starting
at the inputs and ending at its
first marked name has index through
max(B,I), counting an initial mark
as already reached. This follows
from weight in the ground calculation
and the corresponding count bound
for unmarked rules in the unary
calculation. For that bound use
p at U and C, ignoring S which
cannot return. A return from a
marked index below J₀ has output
at most J₀+B. In particular long
runs of low indices cannot jump
directly to near N.

For a marked index n≥J₀ each return
is bounded by B or by n plus its
corresponding offset. Every finite
offset is attained by a path to
the corresponding name, through
unmarked active rules and the
parameter paths of active low
boundary names. All cutoffs here
retain the latter through J₀. If the
start is unary these projections
on a fresh parameter give the
target on the same parameter.
These assertions are exactly
parts 2 and 3. They also upper
bound call paths under arbitrary
restrictions, since removing
rules cannot add calls.

## 3. One nonpositive diagonal

Interchange the two families if
necessary so that d≤0. With this
ordering let

    e = max(a,b+c).

If e≤0 every directed cycle in
the two-vertex graph has nonpositive
weight. After an initial input mark
or a low return as in §2, the whole
path can gain at most W before
the next low return. Indeed remove
cycles in the numerical walk to
bound its total increment. A simple
path has at most one edge. Hence
both families through N suffice
by forward closure.

If e>0 use a finite ceiling H≥N
on X only and keep all Y active.
For H>N delete X_H using the free
name X_{H+e}. There is an actual
path to that name from X_H. Use
the maximizing direct return, or
the return through Y_{H+b} followed
by its maximizing return to X.
All intermediate marks on this
chosen path are active.

Before X_H is used, no call path
from the inputs can reach X_{H+e}.
Indeed take the last active X on
such a path. Without a low return,
the net gain to the next X is at
most e since Y self transitions
have nonpositive offset. The last
active X has index at most H−1.
Without a last X, or after a low
return, §2 bounds the index at
the next X by max(B,I,J₀+B)+W.
This proves the required exclusion,
even if the same free name occurs
literally in some high Y rules.
Thus §1 gives descent to H−1.

Every full proof is finite and
fits some X ceiling. Hence X
through N suffices. From these
inputs every needed Y has index
at most N+W, using b for entry
from X and d≤0 for continuation
without a low return. Take these
two finite ceilings.

## 4. Two positive diagonals

Assume a,d>0 and set

    u = c−a        (−∞ for absent c),
    v = d−b        (+∞ for absent b).

Outside (1) these are different.
Choose an integer δ of absolute
value ≤2W+1 with

    δ > min(u,v),       δ−1 < max(u,v).

For instance take one more than
the smaller finite threshold,
or the larger one if only that
is finite, or zero if both are
infinite.

At H≥N take X through m=H+δ and
Y through n=H. At H>N delete X_m
first. If δ>u use X_{m+a}, beyond
its ceiling since a>0. Even the
largest Y only reaches m+a−1 or
less in that column, since n+c<m+a
when c is finite. All smaller X
are also short of the target and
§2 handles low entries. If instead
δ>v use Y_{m+b}. Then m+b>n+d>n
and the same reasoning applies.
The chosen maximum is reachable,
so §1 allows the deletion.

Now m has decreased by one. The
difference of ceilings is δ−1.
If this is below u, Y_n has a
private return to X_{n+c} beyond
both the X ceiling and the largest
active X return. If it is below v,
use instead Y_{n+d}. In either case
delete Y_n. These two operations
reduce H by one. Any full proof
fits such ceilings for some H, so
the pair at N suffices.

## 5. Finite support

Apply §§1–4 first to the ground
pass. Let Q be the maximum of
N and its two retained ceilings.
Restrict the other K through
weight Q+B, the U first indices
and C stack indices through Q+B.
This loses no forward reduction
from the inputs. Indeed unmarked
calls cannot increase weight
past B and the retained marked
rules give weights through Q+h.
A ground name outside a retained
ceiling may appear but is free.
The same bound covers the ground
root edits, by their derivation
using only available small or
unmarked rules. Hence there are
only finitely many ground rules
to take into the second pass.
Keep this stack restriction fixed.

Apply §§1–4 to the unary pass.
Increase I if necessary to include
every numerical label in the
retained ground right sides. Let
Q′ be the maximum of the N and
the two ceilings in this second
pass. For unmarked U and C take
also p≤Q′+B. In fact an opening
of a retained R or Z has new mixed
counts through max(B,Q′+h). Those
of an unmarked U or C do not
increase past the larger of B
and its own count. S does not
call a mixed rule. Thus the bound
is forward closed, including the
uses of positive-stack C on the
left paths in U. The number of
additional S needed is finite.
Take the maximum S index among
the inputs and all retained ground,
U,C templates before editing the
unary paths. Each S rule introduces
only equal or smaller S indices.

In both passes a finite common
reduct witnesses every equality.
Thus forward closure from the
inputs suffices for omission of
unneeded rules. All retained rules
and their finite edits are sound
also in the original full system.
Keep the finitely many symbols
mentioned without rules as free.
The [finite lemma](2026-12-14-sole-uniform-spines.md)
now applies after the root and
parameter path edits from part 1,
giving the [decision](2026-12-14-sole-uniform-exits.md).
