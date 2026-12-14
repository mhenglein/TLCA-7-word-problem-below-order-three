# Different addresses can resolve a positive tie

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-address-route.md) · [review](../reviews/sole-uniform-address.md) · ordinary theorem

**Uniform decision on a larger class.**
Use the [first-return procedure](2026-12-14-sole-uniform-exits.md)
for P x y=x (y V₁ … V_d). In either
pass with a tied table

    a b
    c e

where a,e>0 and a+e=b+c with
all four entries finite, do the
following extra test.

1. At ceilings m=H+c−a and f=H
   consider the two highest rules
   and their common missing target
   in the second column at index f+e.
   Compute the two sets of
   [minimum addresses](2026-12-14-sole-uniform-address-paths.md).
   Minimize the number of right
   choices first, then the left
   choices. Use eventual comparisons
   of affine functions of H.
2. If costs coincide, accept this
   pass when the two sets differ.
   Otherwise accept if the more
   expensive set **cannot** be
   written as all concatenations
   of some nonempty prefixes with
   the entire cheaper set. See
   [the finite test](2026-12-14-sole-uniform-address-transport.md#4-joint-deletion).
3. If each pass either avoided
   a tie or succeeded here, use
   the original decision with the
   joint ceilings of that section
   in each successful tied pass.

This decides unrestricted βη
conversion of two finite words
uniformly on this class, even on
divergent inputs. The reason is
that [transport between equal terms](2026-12-14-sole-uniform-address-transport.md)
forces a whole set of suffixes
to match. [Lean](SoleUniformAddress.lean)
checks this step on traces assuming
the properties proved on paper.
The general one-letter question
is **open**.

## An infinite tied family

Write x^i y for i right nested
actions of x on y. Use four
independent positive integers.

    E_i(x,y) = (x x) (x^i y)
    T_i(x,y) = (x^{i+1} y) x
    L_{i,j}(x,y) = E_i(x,y) T_j(x,y)
    V = L_{a,b}(x,y) L_{c,e}(y,x)

Use d=1 with slot V. Both tables
have the four displayed entries
a,b,c,e. Indeed with x zero and
y high, E makes M or R at offset
a, T makes F or Z at b, and
the interchanged terms can only
supply offsets through zero. In
these last terms no zero operator
raises the high leaf. The remaining
products have only low counts,
apart from the original high
operator in the first application
to V, whose return has offset
at most zero. With y zero use
the interchange. This proves the
tables by the two calculations
of the previous test.

At a tie the minimum sets are
singletons with the following
words, reading from left to right.

| Pass | First source | Second source |
|---|---|---|
| ground | L^{m+1} R L² | L^f R R L² |
| unary | R L^{m+1} R L | R L^f R R L |

For instance the first source
takes the left half of V and
then follows the operand of E
acting on T. The E operator has
two prefixes in the ground pass
and one in the unary pass. At
the second source the left half
of V is rigid, so access to the
right half uses just R. The two
additional left runs and initial
rights follow [the address table](2026-12-14-sole-uniform-address-paths.md#2-how-to-compute-the-sets).
Neither word can be a suffix of
the other at large m,f. This
settles the all-one case at the
end of the previous test, and
all positive choices of the four
exponents, tied or otherwise.

## A limit

With four slots instead, take

    E₁(x,y), T₁(x,y), E₁(y,x), T₁(y,x).

Both tables are again all ones.
The same calculation of the four
maxima applies. In the unary pass
the first source reaches the
target by L² R. The second uses
R L^{4f} R. The first word is
indeed a proper suffix of the
second at large f. These are
singletons, so the test leaves
this pass open. Can the siblings
along the matched suffix rule
out the competing comparison?
