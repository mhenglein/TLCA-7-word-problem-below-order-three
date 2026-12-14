# Where the second missing symbol occurs

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-address-route.md) · ordinary proof, part 1

Use the same hypotheses as [first
returns](2026-12-14-sole-uniform-exits-system.md)
and a pass in which the table is

    a b
    c e

with a,e positive, b,c finite and
a+e=b+c. Write d for the number of
slots. Use X,Y for the two families
of this pass. At large H take

    m=H+c−a,      f=H,
    P=X_m,        Q=Y_f,        D=Y_{f+e}.

Here P,Q denote boundary names and
the original letter is understood.
Take X active through m and Y
through f. Thus D is free. Both
P,Q attain it, since m+b=f+e.
No other active rule introduces D
in its template. Indeed in either
pass high second-family indices are
introduced only at boundary rules,
directly by a high operator on
zero. Smaller active indices have
strictly smaller maxima. The root
edits of the previous proof cannot
introduce a new high second-family
name.

## 1. Addresses

Work with stripped terms. At a
rigid term expose J if possible.
Take L to its left child or R to
its right child, stripping any
positive ordinary prefixes there.
A stack or inert head stops.
Each such choice respects equality
at the given ceilings. There is
no test on the parameters of a
free unary symbol encountered at
the endpoint.

Start P or Q on its fresh inert
parameter in the unary pass, and
use just the constant in the
ground pass. A direct word is
an address to D with no P or Q
after its start. Use the cost

    (number of R, number of L)

in that lexicographic order. It
adds under concatenation. A proper
suffix is strictly cheaper.
For each start keep **all** direct
words of minimum cost. Denote the
two finite nonempty sets by L_P,L_Q.

## 2. How to compute the sets

Use the shape evaluation from
[the ground](2026-12-14-sole-uniform-exits-ground.md#3-calculating-the-two-rows)
or [the unary calculation](2026-12-14-sole-uniform-exits-unary.md#2-computing-first-returns-from-the-boundary)
at the corresponding index. Mark
each product in A creating D.

* From P these are exactly the
  occurrences (x^k y) x with k=b+1.
* From Q use (y^k x) y with k=e+1.

Indeed the zero operand must be
a leaf. The high value in the other
operand comes from the high leaf
by zero or more prefix increases.
The boundary subscript at a high
operator of level p is p−1 in
both passes. This calculation
also allows k=0 in the first row.
An overlap in the two patterns
does not identify any symbols.
The resulting D is a nonstack
base, possibly under prefixes.

Associate the empty word to each
of these occurrences at its own
stripped result. Read back towards
the root of A, **prepending** words
as follows. These operations are
on the actual shapes at the given
assignment.

| Side containing the selected call | Operator | Prepend |
|---|---|---|
| left | nonstack | L |
| right | stack n_j | L^{dj} |
| right | nonstack with count p | R L^{dp} |

Finally the ground P has no extra
choices. The ground Q has its
outside stack n_f, contributing
L^{df}. Unary P has no extra
choices. Unary Q has its extra
application and f further nonstack
layers, contributing R L^{df}.
The end of this last segment is
stripped A because A there is a
nonstack. Keep the least cost and
all the resulting words at this
cost.

## 3. Exactness of the list

First these words really are direct.
An ordinary nonstack product gives
the stripped operator by L, also
at C or S after exposing the unary.
Its right child on a nonstack
operand goes through p layers of
two nonstacks, each with d left
choices to the previous stripped
input. When p=0 take just R.
A stack on a nonstack gives its
argument after dj left choices,
including no choices at j=0.
This proves the table including
the last outside actions.

Along a route to a selected name
all intervening unary calls allowing
access to their parameters are active.
In the ground pass this is automatic.
In the unary pass no new high U or C
could enclose the selected call in
its argument. In these calculations
a high count comes only on the
original parameter. Thus any such
enclosing name uses a low count,
including any boundary symbol there.
Similarly the intervening left paths
in the two-nonstack layers have
literal J nodes, possibly with S
at the initial product when the
slot is y. Passing through a literal
parameter on those paths never
requires opening a second P or Q.
The target is itself free. The
constructed words use at most h+1
right choices.

Conversely in a direct word every
visit to D must come from the
initial template. Only P or Q
could supply a new D. Other active
unary templates can supply copies
of their arguments. A path using
such a copy to reach D must enter
that argument, since choice in a
template commutes with parameter
substitution up to that point.
The only path there using just L
up to first entry is the prescribed
left path. Any other way of reaching
a copy uses at least one R, hence
is more expensive than entering
the argument by the prescribed path
and continuing there. The latter
still avoids P,Q. The initial ground
root edits do not move a choice
past a J.

For explicit two-nonstack products
the same fact follows by treating
the two stripped inputs as distinct
formal parameters. At the operator
the all-left entry is immediate.
To the operand the first R is
necessary. The remaining all-left
path through the layers to the
operand is prescribed. Any other
entry into a copy of that operand
requires an extra R. The terms
formed on the two parameters have
no new D there, since two-nonstack
products add only S. Low prefixes
on a copied parameter cost nothing
to strip. Thus even when the
two actual parameters coincide,
one can trace a minimum word back
to one of its syntactic origins.
More explicitly, start with the
formal product and stop at the
first formal argument on the path,
before consulting its contents.
If a more expensive path was used
to that argument, replacing it
would contradict minimality.
Apply this recursively in the
selected child of the original
tree. These arguments show that
§2 gives every shortest direct
word, including when the selected
call is present more than once.

## 4. Effective dependence on H

All formulas are stable for H≥J₀+2W+1,
with the constants of the earlier
calculation. Each prepended left
run is affine in H, because
every level used is either fixed
or H plus a fixed integer. The
number of right choices and their
order are fixed. Combine adjacent
left runs and allow runs of length
zero, including at both ends.
Comparing costs therefore needs
only eventual comparisons of
affine integers. Use the same
observation to test equality
or suffix containment of the
addresses, with a possible partial
first left run in the suffix.

All these eventual comparisons
give actual thresholds. For example
for A H+B with integer coefficients
and A nonzero, H>|B| suffices to
decide its sign from A. Take a
common bound over the finitely
many tests used. No address length
bound independent of H is needed.
