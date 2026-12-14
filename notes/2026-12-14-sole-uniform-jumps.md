# Both bounds rise in a single slot

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-jumps-route.md) · [review](../reviews/sole-uniform-jumps.md)

**Uniform decision by ordinary proof.**
Use the following letters where x^s y
is nested on the right, s≥1.

    P x y = x (y V)
    E_s   = (x x) (x^s y)
    V     = E_s | x V | y V | V V.

Every occurrence can have its own
exponent. This includes (x x) (x y),
the [previous mixed test case](2026-12-14-sole-uniform-double.md).
Both ground and unary indices can
increase without bound. Their largest
one-step rises in the two growing
families agree, at the largest s
anywhere in V. Its position need
not be on the first branch.

Given the letter and two nonempty
finite words on it, the following
procedure decides unrestricted
untyped βη conversion, even when
both words diverge.

1. Use [the one-slot evaluation](2026-12-14-sole-uniform-jumps-products.md).
   Let h be the height of y V counting
   leaves at zero. Take L to be the
   maximum of 2h+10 and all numerical
   subscripts of names in the two
   resulting terms.
2. Take the ground and unary rules
   through L in every subscript.
   Substitute out the possible fixed
   alias at K(1,0) and expose one
   unary root in a ground right side
   as specified in [part 2](2026-12-14-sole-uniform-jumps-cut.md).
   Keep the other names encountered
   as free symbols. Only finitely
   many are needed.
3. Use the [finite lemma](2026-12-14-sole-uniform-spines.md)
   and return its answer.

In both passes of part 2 the largest
new subscript at a finite ceiling
is private to one rule. A shortest
path detects this rule even when
the occurrence is deep inside an
operand. The positive-stack names
must be bounded before applying
the argument to a high prefix.
No effective bound on the shortest
distances is needed for the algorithm.

## A less useful measurement

The [initial idea](2026-12-14-sole-uniform-jumps-route.md)
was to follow only left choices
on the two stacks. In the notation
of part 1, from M_j this gives
gj+b steps to M_{j+t}, counting
j for each y and one for each
binary step. From K(i,j), i≥2,
it gives a(i−1)+gj+b+1 steps
to K(i−1,i−1), using the additional
one for the square applied at
the first core. Consequently one
can assign an integer decreasing
by one at each left choice, with
one arbitrary origin for each
residue modulo t on the M sequence.

But on V=E₁ E₃ the next **left**
index is j+1, while a right branch
contains j+3. Stopping at the
largest permitted index per residue
does not by itself bound the other
two pending rules. The proof above
uses the maximal occurrence directly.
There is no need to synchronize
the offsets b_i of part 1.

The one-letter question remains
**open**. For instance, can the
same deletion argument handle
both (x x) (x^s y) and its
variable interchange in one slot?
The two orientations could then
introduce a common symbol.
