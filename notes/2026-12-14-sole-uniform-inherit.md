# Few right turns identify a common parameter

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](2026-12-14-sole-uniform-inherit-route.md) · ordinary argument for review

Work after the ground restriction of
[the two-square argument](2026-12-14-sole-uniform-both.md).
This is a lemma about its **unary** application,
conditional on that restriction. Its proof uses
the following facts of §§1,4 there.

* Call U_j and Z_{j−1} labels of index j.
  Include U₀, and use Z_{j−1} only at j≥2.
  A label occurs literally on its parameter
  in a syntax tree. A prefix or stack is not
  itself a label.
* The remaining K rules are finite. Each
  either has a fixed J opening or is inert.
  A left walk from a rigid value reaches such
  a K by passing through literal subterms and
  the finite spines at names.
* Let H be as in §4 there. Choose a number D≥H
  at least the greatest label index in all
  remaining ground rule bodies. Choose an
  integer g≥1 bounding C,A₀,R,G above.
  Any new label above D in an active unary
  opening occurs directly on the **original**
  parameter. Its source is U or Z, of index
  at least its own index minus g. Q and S
  add no label above D.

Use actual exposed left and right choices and
prefix stripping. Only a right choice costs
one. Use any finite ceiling on the rules as in
[the direct proof](2026-12-14-sole-uniform-direct.md).
Do not take a projection from an inert name.

## 1. Origin of a high label

Suppose a path from t with b right choices
ends at the root of a label of index n>D+bg
on a parameter v. Then t already contains a
literal label of index ≥n−bg on **that very
term v**. No equality or reduction of v is
used here.

For a segment with no right choices, any
root label above D is inherited without
increase of index. Strip any leading prefixes.
At a literal J the left step is to a subterm.
At Q, S, Z the left step is to the parameter.
At U_j the fixed spine to the parameter itself
has only J before the first product. That
product has root J, Q₀ or Z_{j−1}. In the last
case its index is exactly j and its parameter
unchanged. An inactive root ends the walk.
Upon entering a K the rest of such a walk
has root labels at most D, by applying the
same description to successive ground bodies.
This proves the assertion at zero cost.

For a segment of zero or more left choices
after stripping, then one right choice, inspect
**every literal** of index n>D+g in the
result. It comes from a literal on the same
parameter in the initial term with index at
least n−g. In fact at a literal J a right
choice just takes a subterm. At a name on
this initial left walk the right choice can
use its own rule. An occurrence in a copy of
its parameter is inherited. A new occurrence
satisfies the single-rise bound with that
name as source. There are also intermediate
positions inside the U spine. On a literal J
of the opening the same bound from U applies
to the right sibling. At the last Q₀ or Z
a right choice uses its own rule, but the
only possible high source here is Z with
exactly the original U index and parameter.
Thus no two increases are charged to the
same turn. Following a ground K first cannot
supply n>D+g. This proves the segment bound.

Apply the bound backwards over b segments,
beginning with the zero-cost suffix. Every
remaining threshold is large enough for
the next step. This proves the assertion.
For paths stopping after left choices this
estimate concerns the **root**. Arbitrary
siblings need the extra allowance of §3.

## 2. A comparison in the ceiling argument

Use the simultaneous stages T_i of the direct
proof. At stage i assume separation in this
ceiling congruence at every later stage. Thus
a later label matches only the same symbol
when both terms are in that later set. Equality
of parameters at equal unary labels holds at
any ceiling. In particular at U_j one follows
the d left choices, or takes the parameter at
an inert unary match along the way.

Let X[z] and Y[z] be rigid templates on an
inert rigid hole z, each with the following
properties.

1. Every literal of index >D in the template
   is on z. Substitution of an arbitrary rigid
   term in T_{i+1} gives a term in T_{i+1}.
2. There is a formal projection path with at
   most b right choices to a later root of
   index n>D+bg on z. It has no earlier visit
   to a later root. Here n and the target
   symbol may differ for X and Y.

Then for rigid r,s in T_{i+1},

    X[r] ≈ Y[s]    implies    r ≈ s.

**Proof.** Use least-size rigid representatives
r′,s′ of the two classes in T_{i+1}. Both
exist without a decision procedure. We still
have X[r′]≈Y[s′]. Take the path for X[r′],
transporting equality from Y[s′]. Both sides
stay in T_{i+1}. Indeed a higher root before
the endpoint on the matching side would
force the same root on the selected side
by higher separation. All other root steps
preserve the next set. At the endpoint,
higher separation gives the same label on
a parameter v≈r′. Transport uses the very
same choices, including the number of rights.

By §1 the term Y[s′] contains a label on the
literal v with index >D. Either this label
comes from the template, in which case v=s′
and we are done, or it occurs inside s′. In
the latter case v is a **proper subterm** of
s′, is rigid and belongs to T_{i+1}. If the
parameters are not equivalent this forces

    size(r′) ≤ size(v) < size(s′).

Interchanging X and Y gives the reverse
strict inequality. This proves the result.

There is also a useful one-sided form. Suppose
a template X satisfies (1) and (2). Then
X[r] cannot be equal to r in T_{i+1}.
Indeed the same transport from a smallest r′
would give a proper subterm v of r′ equivalent
to r′. This form needs only a path on X and
closure of its instantiations. It does not
require a predicate identifying a ground
left sibling with a parameter occurrence.

## 3. Along a selected path

In a formal path beginning at a U or Z on z
with at most b right choices, every **literal**
of index above D′=D+(b+1)g at any visited
position is on z. To see this, the zero-cost
suffix ending at that position can expose
siblings in a U spine. Each such sibling
has at most one extra increase from that
U. All other literals in the suffix are
inherited from its start or a ground body.
Thus we may charge one extra g for arbitrary
support on the final left segment, then
use the one-turn segment bound backwards.
Only the original root can supply the
required high literal.

In particular the two-template comparison
applies, using D′ as its baseline, to each
intermediate position of such a path, provided
the remaining path reaches a later symbol
on z of index >D′+bg with no earlier later
root. The remainder is still formal, since
the entire chosen path on z cannot pass
through the inert hole.

For the simultaneous positive tie choose
**any** occurrences of the two maximum F
records. In the U_j opening use (x^C y) x,
using the initial y x if C=0. In the
Z_{i−1} opening use (y^{R+1} x) y.
By [the high table](2026-12-14-sole-uniform-both.md#4-the-unary-table)
each selected product gives Z_{i+R−1}(z).
These occurrences need not be whole arguments.
In the Z rule take the right child and the
d(i−1) left steps through the initial layers
to A*(σ^{i−1}z,n₀).

Here is a bound b=h+4 on the right choices.
Follow the selected subexpression backwards
through its use in each enclosing product,
to reach its stripped value.

* At a spine attachment to a rigid operator
  go left to the attachment and then right.
  At the second slot of the Z calculation the
  product is instead (σ^i z) · v with nonstack
  v containing the selected record. One right
  choice and the i layers of d left choices
  suffice to reach stripped v. At the initial
  y x in the U calculation only d−1 left
  choices are required.
* Within a V the selected branch is a
  nonstack. Stripping the result, if the
  selected branch is the operator take its
  left child. If it is the operand of n_t
  use dt left choices, including zero at
  t=0. If it is the operand of σ^p w with
  rigid w, take a right choice, dp left
  choices and any needed stripping. This
  follows from the two-nonstack formula,
  including p=0. A designated square cannot
  be a proper ancestor of a selected record
  in the original syntax.

All long sequences of left choices in this
description are either ordinary syntactic
descents or descents to unary parameters
by their prescribed spines. A high unary
root in the opening cannot be a proper
ancestor of the selected copy because
its parameter is z. The additional step
through Z or Q on the spine of a low U
has at most the same shifted index as
that U when it is a Z. This proves avoidance
of later roots until the selected endpoint.

Take i large enough that both assigned indices
exceed D′ and i+R>D′+bg. Each proper
**rigid** intermediate position is now a
template as required in §2, at baseline D′.
A prefixed position cannot match a rigid
source. The closure
on arbitrary arguments in T_{i+1} follows
from the stage inequalities applied to the
same path. If such a position matches either
current source, the latter's own selected
path provides the reverse comparison. Thus
the parameters must match. At a return to
the same source one can reuse the original
lower representative exactly as for a
constant. This gives no permission to do
so at a match to the **other** current symbol.

The remaining problem on the unary side
is now a same-parameter comparison on a
selected path. The ground simultaneous cut
is a separate obligation. Neither one is
settled here for arbitrary nested arguments.
