# A first-return decision for the y-headed family

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-exits-route.md) · [review](../reviews/sole-uniform-exits.md) · ordinary theorem

**Uniform sufficient test.** Given

    P x y = x A,       A = y V₁ … V_d,

and two finite nonempty application
trees on P, the following cases
admit a decision for unrestricted
βη conversion. There is no assumption
that either word terminates.

* At d=0 use η. At V₁=x or whenever
  all bottom pairs have equal leaves
  or all have unlike leaves,
  use the [previous decisions](2026-12-14-sole-uniform-guide.md).
* Otherwise compute two small tables,
  each with two rows and two columns.
  Each entry is a signed integer or
  −∞. Write the entries of one table
  as

      a b
      c e.

  A table needs further work by
  this method precisely at

      a>0,   e>0,   b,c finite,   a+e=b+c.              (1)

  If neither table has (1), the
  decision below applies. There is
  no condition on positions of
  visible leaves or on the sizes
  of the individual increases.

This leaves the general [one-letter
question](../research/questions/Q005.md)
**open**. A tie in this test alone
is inconclusive. Other tests, such
as a [mixed leaf suffix](2026-12-14-sole-uniform-leading.md),
may still apply.

## Algorithm

1. Form the auxiliary syntax of
   [part 1](2026-12-14-sole-uniform-exits-system.md).
   Evaluate the two inputs on n₀
   by the given products. Comparison
   modulo all the equations is
   exact by representatives, the
   contraction identity and C121.
2. Use [part 2](2026-12-14-sole-uniform-exits-ground.md)
   for the ground table and
   [part 3](2026-12-14-sole-uniform-exits-unary.md)
   for the unary table. Each row
   needs one evaluation of A at
   the prescribed large index by
   sorts and counts. The tables
   measure growth up to the next
   visit to either of two boundary
   families. Intermediate visits
   to arbitrary positive pairs
   have already been included.
   [Code for the tables](../experiments/sole_uniform/exits.py)
   takes the ordered list of slots.
3. If the test passes, compute
   [the two restrictions](2026-12-14-sole-uniform-exits-cut.md),
   first on stack indices, then
   on prefix counts. In each pass
   use §2 for N, §3 or §4 for the
   two boundary ceilings, and §5
   for the remaining names. Only
   the second N needs to take
   account of ground definitions.
4. Return the answer from the
   [finite comparison](2026-12-14-sole-uniform-spines.md)
   on the resulting rules and
   free symbols. Every full proof
   fits some ceilings. Decreasing
   them preserves the comparison
   down to the stated bounds. No
   procedure needs to find the
   original proof or its size.

## Consequences

A necessary condition for (1)
in either table is that A contains
**both** a bottom x y and a subtree

    (y^s x) y,           s≥2,

using right nested powers. Indeed
without x y a zero x cannot first
raise the high y. Neither pass can
then have a>0. For the second family
to reach a higher member of itself,
the high operator on a zero operand
must have been raised at least twice.
This can occur only at the displayed
subtree. Unmarked intermediate
rules cannot introduce such a
high second-family name. These
facts follow also by reading the
two tables. Absence of either
pattern therefore suffices.

In particular one may now mix
[the previous cores](2026-12-14-sole-uniform-jumps.md)
and their interchanges anywhere
in the single-slot grammar

    V = (x x) (x^s y) | (y y) (y^s x) | x V | y V | V V,

with all s≥1 independent. The
forbidden subtree cannot occur.
In fact if the last operand of
a product here is the leaf y, its
operator must itself be a leaf.
This handles shared targets even
when the larger of two one-step
increases comes from the other
orientation.

A more stringent test case is the
single slot

    L(x,y) = ((x x) (x y)) ((x (x y)) x),
    V = L(x,y) L(y,x).

Both tables have all four entries
one. At zero x, the first two
cores supply the two larger names.
At zero y the swapped cores do
the same. No increase exceeds one
in either pass. Can the two boundary
rules at the same ceiling be
deleted together in this case?
