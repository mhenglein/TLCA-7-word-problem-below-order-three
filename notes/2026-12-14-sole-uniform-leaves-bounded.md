# When opening one layer does not raise the next indices

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-leaves-route.md) · ordinary argument

For P x y=x A, A=y V₁ … V_d, d≥3,
test the whole tree A by the following
calculation. No assumptions on the
V are needed for the test. A pass
gives a uniform decision including
divergent inputs. In particular it
works for all lists of leaves with
V₁=y, even y alone repeated d times.

## 1. What is bounded

Use the ordinary syntax of [one
layer](2026-12-14-sole-uniform-layer-values.md#1-the-ordinary-syntax).
Use B(a,b) with opening A(a,b).
The latter is rigid by the first
three products. Its root is J,
since a product in that syntax gives
a rigid result only with a nonstack
operator. The two directions in
part 1 §1 there use just the sort
and the prefix identity. The last
slots need no longer recover either
argument. Use full equations and
common reducts as proved there.

At any literal B(a,b) call the two
levels **at the roots** of a,b its
indices. Distinguish a stack n_i
from σ^i u at the same level i.
We bound only the indices of all
literal B subterms for the first
induction.

In the product of two values the
only new B come from a list. There
is a list exactly when the operator
has strictly positive level. If the
operator level is p>0 and the right
level is q, the largest new index
is exactly max(p−1,q). Indeed the
innermost B has these two indices.
All others have a smaller first
index and rigid second input. The
output has level one for a positive
stack operator and zero for a
positively prefixed nonstack. At
a rigid operator the output level
is zero. At n₀ it is q+1, with
no new B.

## 2. A finite test

Let h be the height of A, leaves of
height zero. Pick J=h+2. Evaluate A
using just the product calculation
above at the four assignments

    (n₀,n_J), (n_J,n₀), (n₀,σ^J z), (σ^J z,n₀),

where z is rigid. Require every
new index to be at most J in each
evaluation.

This is exact for the same requirement
at every j≥J with j replacing J.
Each value is either low through h,
or of level j+t for 0≤t≤h with
the original high sort. The high
case comes only from the high leaf
with zero or more successive n₀
operators. Low levels from a subtree
are bounded by its height. At each
product the sort and zero test have
the same outcomes for all j≥J.
A positive level in max(p−1,q) which
came from a high value therefore has
the same difference from j in every
test. A low contribution always fits.
The rigid parts of the arguments
are never inspected.

With neither argument equal to n₀
there is no increase in new indices
above the maximum of one and the
two starting levels. No nonleaf can
supply n₀. At a zero opposite any
level below J the general height
bound J+h suffices. These checks
cover all assignments.

Suppose the test passes. Let m be
the maximum of J+h and all levels
anywhere in the two evaluated words.
Then all indices of all B occurrences
remain at most m. Indeed opening
on two such indices has that bound
on every new index. Copies of the
operands retain their bounds. No
surrounding B index can change,
since a rigid term opens to a
rigid term. Consequently every
ordinary level anywhere in these
reductions is at most m+h. The
extra allowance covers high values
which need not become B operands.
Use [the finite translation](2026-12-14-sole-uniform-layer-finite.md)
with that bound in place of its m.

### The third product in that translation

There is one detail when d=3. At a
K opening in the compiled syntax
the third product can be C_{1,j}(u).
Expand that C once to expose J.
The operands in a K opening can be
as high as its own index plus h.
For definiteness start the finite
selection with K,U,C,S through
m+2h+1 and include also the C
equations required at the roots of
these K openings, with no further
K or U activations. This is finite.
The two presentations imply the same
equations by the C rule. No S root
is needed there since the third
product is not a syntactic bottom.
At U a nonstack second argument
makes the very first product rigid,
possibly named, so the original path
argument applies. All other checks
of part 5 are unchanged. In
particular no use of literal recovery
from the final two slots was needed
in that translation once the bound
on a proof was supplied.

## 3. A class of passing examples

If no bottom of A is x y or y x,
a nonleaf never has a high root
in §2. A first prefix on the high
leaf by the zero would be a mixed
bottom. Thus every new index fits.
This includes V₁=y with all other
slots leaves, and also arbitrary
monochrome slots if V₁ uses y only.
The test itself allows some mixed
bottoms. For example after y y y y
one can append any number of x y
or y x arguments. Their high values
at an initial zero attach to a rigid
operator without inserting a list.

Failure of this test means just
that a new index can grow in one
opening on a particular assignment.
For example in y y y y ((y (y x)) y)
the assignment x=n_J,y=n₀ creates
index J+1 on the left of B. The
[decision on leaf lists](2026-12-14-sole-uniform-leaves.md)
does not rely on necessity of the test.
