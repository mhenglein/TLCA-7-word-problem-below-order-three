# Identifying an arbitrary parameter

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 6](2026-12-14-sole-uniform-spaced-unary-return.md) · ordinary proof, part 7

Use part 6, including its constants
and collapse for necessary tests.
All actions in tests have the
exposure J(s,D(s,0,m,v)). We allow
any operand v. In particular the
first product of U_m on s is
such an action of level m.

## 1. Two opposing jumps

For m≥k+4 consider the test

    F, then dk+d−2 left steps, then F                    (1)

on this action. In matching its
right delay, **no raw image can
occur on the left walk through
the test position**.

Indeed suppose such an image
occurs. Its left child r leads
by left steps to the rigid
second input z′ of the current
layer. The right child must be
rigid. It is a slot evaluated
on two nonstacks, one with stripped
part s and the other z′. Hence
at most h left choices lead to
s or z′, following stripped
operators. This includes the
first spine product whenever
it is considered. On the raw
side that right child exhibits
σ^{N−2}r by a left walk and F
well after those h choices.
Thus z′ or s has a jump to r.

In the z′ case this gives a
cycle of left steps and a jump.
In the s case r has a jump back
to s by continuing down the
original delay to the observation
at k+2. Both are impossible
by part 6 §1. This proof needs
no assumption on s or r.

Consequently an image of a
nonraw rigid expression x in
O_{a+g} cannot match an action
of level m≥k+4. Expose x and
take its right child, which has
a symbolic expression in O_{a+2g}.
The preceding test follows that
expression literally through
the left choices. Its final
count k lies strictly between
the ordinary bound a+4g and N.
Indeed the left run costs g
and the last F at most g.
This proves the exclusion.

In particular a matching action
against any rigid image in O_{a+g}
forces that expression to be raw.
Whenever the comparison of images
holds at a ceiling where the action
exposes, the actual left comparison
then gives r equal to s there.

## 2. Short contexts

An ordinary context f is a unary
name, or a residual of a U on
the left walk before its parameter.
Let m be its index, using the
original U index at a residual
and one at Q. Use q for its
positive remaining left length
through d. We discuss contexts
with J exposures throughout.
For inactive names a separate
parameter step will be used.

No action of level t>5g can agree
with any of the positions of a
U before the first product. At
such a position the left child
of the action, say v, would lead
by left steps to the parameter s
of U. The right child is a slot
on n₀,σ^m s. If rigid it leads
in at most h(1+dh) left choices
to s or a ground K. Indeed a
nonstack operator takes one left
choice, a zero adds no step, and
a positive stack on a nonstack
takes at most dh. A pair giving
a K can stop there. The prescribed
right observation σ^{t−2}v comes
later. A K cannot supply it by
the absolute bound, and from s
this would close a cycle via v.
For this last use lower the jump
threshold from B to 4g, valid
by the same proper-subterm proof
in part 6 §1.

Here is another useful bound.
In an f presentation on s, its
last position before the parameter
cannot have a two-right-choice
observation of count above m+7g
on s. Choose a minimum size
representative of s as in part 6.
All counts above m+g in the
last position are on proper
subterms of this representative,
since they occur inside the
parameter. After two right
choices and the left runs this
still holds above m+6g. Thus
the observation would equate s
to a strictly smaller term.
In particular at a raw match
there, the left child identifies
s with r and the test at N−2
implies

    m ≥ N−8g.

These facts hold also with the
parameter in the ambient extra
system. For the exclusion we
use minimum representatives in
the collapsed system after the
left comparison there.

## 3. Following an ordinary presentation

Suppose Φx agrees with f(s) for
nonpure rigid x in D_B. Follow
the q choices on both sides.

* A symbolic raw position before
  the endpoint can only be the
  last one by §2. At a ceiling
  where all these choices exist
  the endpoint on that side is
  r up to equality, and m≥N−8g.
* Otherwise the endpoint has a
  nonpure symbolic expression
  in D_B. For x initially in O_a
  this expression lies in O_{a+g},
  and m<k+4.

For the second statement suppose
we reach pure syntax during the
walk. The actual endpoint then
has an E_{B+g} representative.
If m<k+4, the entire presentation
on this representative is in E_M,
contradicting part 6 §2. Otherwise
the last position presents an
action of level m, including
at a U first product. A pure
position through that point
cannot supply (1) from E_B.
At the last position take the
right child and use (1). No
raw position can intervene by §1.
No pure position can supply k.
Thus k prefixes on a nonpure
argument must give s upon
stripping, again contrary to
part 6 §2. This proves the
nonpure assertion. At O_a the
ordinary left bound and §1 at
the last position give the
remaining claims.

## 4. Recognizing a mark

Take i=N+δ, δ>w+10g+10. Suppose
an image of a rigid x in O_{a+g}
matches U_j(s) or Z_j(s) at
i−w<j≤i. For Z use §1. At U
take d−1 left choices to its
first product, an action of
level j. An earlier raw on
this path is excluded by §2.
Use §1 at this product with
O_{a+2g} instead of O_{a+g}
in its calculation, still valid
since a+5g<k. At the actual
comparison ceiling where the
mark is active we therefore get
r and s by the **same** left
paths of length d for U or
one for Z. Thus we get equality
of parameters at that ceiling,
including in the original system
before collapse.

Two marks can match only at the
same type and index. At U read
the count by F. At Z the right
child is rigid and F taken j+1
times reaches n₀ with all
intermediate positions rigid.
This also distinguishes the types.

## 5. Walks needed for small representatives

Take a nonpure symbolic rigid x
in O_a, v=Φx and 0≤p≤a.
In D(r,0,N,σ^p v), no position
before the end of the dN left
choices to v can agree with a
mark. Indeed U_j would require
a right prefix count j. All
layers use two nonstacks and
the slot counts here are
through max(N−1,p).

Against Z_j(s) match the left
child to s. It leads to v by
left choices. The right child
must be rigid and have the test
on s of count j−2 after d(j−2)+d−2
left choices and F. But on an
attachment its left walk reaches
r or the stripped second input
of the current layer within h
steps. At a first product with
rigid operator use the very
same argument on its operand.
At a first product with prefixed
operator, possible only in the
last layer, the child is instead
the p layers on that operand.
Take dp more left choices to
its stripped result before
the h-step argument. These
lengths are less than d(j−2).
The stripped second input lies
on the left walk from s. Reaching
it gives a cycle with a jump.
Reaching r gives a jump of
count above M+4g from r to s,
impossible by part 6 §3 since
s leads to the nonpure image v.
This proves the exclusion.

We also need the d choices from
ordinary U_m(v), m≤a, with v
arbitrary. At a proper intermediate
position a U mark is again excluded
by the right count through m+g.
A Z mark is excluded before
the first product by §2. At
that product the left children
give equality of the parameters,
and the two-choice count j−2
violates the bound m+7g of §2.
Thus these paths too have no
intermediate mark.
