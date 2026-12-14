# Seeing a prefix inside a slot

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [cost](2026-12-14-sole-uniform-final-y-cost.md) · ordinary proof, part 3

Keep part 1's hypotheses,
ρ, c and q(l)=h(l+2). Work
in the [unary systems](2026-12-14-sole-uniform-spaced-unary-system.md)
after the ground restriction
of part 2. As in [the argument
with consecutive rights](2026-12-14-sole-uniform-rightmost-unary.md#1-symbolic-input),
I retains special syntax.
In fact *either* argument
retains special syntax in a
product. In an operator it is
preserved by R or by the
stripped nonstack argument.
In an operand use the final y,
the W rule or the immediate
special products. The designated
squares S,T also retain it.
Hence it suffices to have any
occurrence of x.

## 1. Paths with few left choices

Work with ordinary full unary
exposures for necessary tests,
including after the [collapse](2026-12-14-sole-uniform-spaced-unary-return.md)
of a target extra system. Do
**not** strip during the paths
of this section. All intermediate
positions must be rigid. A test
ends at a positive actual prefix.
Fix a rigid parameter s.

Here are two bounds for such
tests.

* In D(s,l,m,v), started with
  m−l>Q layers, any path of
  length through Q with at most
  ρ left choices to a positive
  prefix visits the rigid class
  of s before its end.
* In V_j evaluated at σ^i s and
  a rigid z with more than Q
  further such layers, any path
  with the same bounds either
  visits s or sees exactly σ^i s
  at its end.

We prove both assertions in
detail. Write C(b,I) for the
following property, now on
nonstacks. Every such path
with at most b left choices
visits s before its end, or
uses exactly b and has end
in I. Here I is a set of
positive prefixes, understood
up to equality. Include paths
of length zero. Use the vacuous
convention for b<0. As in
[part 1 §1](2026-12-14-sole-uniform-final-y-cost.md#1-a-property-of-paths),
first impose a maximum length
p. Use b≤ρ.

A layer A*(σ^a s,v) on a nonstack
v preserves C(b,I). At length
zero this is rigidity. For p>0
it needs the property on v only
at p−1. At b=0 use the final
right child. At b>0 the second
input is rigid. The slot entered
after m≥1 left steps has
c(V_{d−m})≥ρ>b−m. It has
C(b−m,∅) at length p−1 by the
slot calculation below with v
at its stronger bound. At d
left steps the path reaches
v itself. This proves the
layer assertion, by induction
on length, and gives the same
result for any delay with these
first inputs.

Here is the slot calculation at
length p after establishing the
delay assertion there. For inputs
σ^a s and rigid z satisfying
C(b,∅), if c(T)>b then T*
satisfies C(b,∅). If c(T)≥b
we may instead allow the endpoint
σ^a s when a>0, at cost b.
This is immediate on leaves.
For a product use structural
induction. At a literal x
operator the left child is s
and the right delay preserves
the operand bound. The latter
also holds at the designated
square opening. At any other
operator the left is rigid
and a right choice gives the
operand directly. Use budget
b−1 on that operator and b on
the operand. This proves the
calculation and completes the
induction. For the first of the
two stated bounds, the innermost
operand v can even be a stack.
The innermost layer is rigid,
so allowing p=0 there suffices
with the stated number of layers.
For the second apply the first
to z and use the slot calculation.

## 2. A path which attains the cost

Choose V_t and an eligible x
with cost ρ. In an action of
level m on s take

    F, then dl+d−t left choices, then F,
    then the path inside V_t to x.                          (1)

For 1≤l≤m−2 this gives σ^l s.
The second input of block l
is rigid. In the slot use L
on a nonleaf operator or on y,
and F for the operand, adding
l more consecutive rights if
the operator is literally x.
The final y supplies the latter
choices. No L selects a literal
x operator by eligibility. The
inside path has length through
q(l) with exactly ρ left choices.
Every intermediate value is
rigid, including positions on
the inserted delays. An S_l at
x x occurs only on selecting
the second x.

We will need the following
description of any intermediate
rigid position **inside** that
slot path, including its start.
Its right child if rigid reaches
s or z, the second input of
block l, by at most dl+h
left choices. Indeed at a slot
subtree follow stripped operators.
A literal x operator adds at
most l layers to its right child
before the operand. These have
two nonstack inputs and cost
dl choices or fewer to the
stripped operand. If the position
is itself in such a delay, the
right child has only a shorter
one. Inside a slot result each
further left choice after this
delay follows the stripped
operator to s or z within h
steps. This applies also when
the operand before the delay
was prefixed.

## 3. The cost of testing a parameter

Choose g₀ satisfying [the original
ordinary bounds](2026-12-14-sole-uniform-spaced-unary-system.md#2-two-kinds-of-bounds).
Set g=(20h+100)g₀ or larger.
Count a consecutive right walk
as in [the previous estimate](2026-12-14-sole-uniform-rightmost-unary.md#2-counting-walks).
A path with at most 2h+6 such
walks and arbitrary intervening
left walks increases the level
bound by at most g. Indeed its
cost is through (4h+13)g₀.
This also applies to the bounds
on arguments of high counts,
and to ordinary levels on a
symbolic path until raw. The
last calculation uses O_j
for j≥g. The high count property
uses the bare arguments as
in [the original proof](2026-12-14-sole-uniform-spaced-unary-return.md#1-bounds).
Each path (1) has at most h+2
right walks, including the first.

Thus the strict decrease used in
that proof applies to **any**
path with at most h+2 right
walks seeing a count above 3g.
At a representative the observed
argument agrees with a proper
subterm. This follows by starting
the bound for that property at
g₀ and using the path estimate.
In particular for such an
observation on u giving w after
stripping, minimum representative
sizes satisfy

    size(w) < size(u).

We allow these paths as jumps
in the earlier arguments. A
preceding left walk can be
included without further right
choices. The mixed path descent
through a unary name still works
since a jump taken partway through
that name includes those left
choices in the same jump.
