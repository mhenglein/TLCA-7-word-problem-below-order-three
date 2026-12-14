# All arrangements of the four blocks

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-pair-route.md) · ordinary proof with a [kernel-checked case split](SoleUniformPair.lean)

Take arbitrary positive a,b,c,e. Use

    E_i(x,y) = (x x) (x^i y),      T_i(x,y) = (x^{i+1} y) x,

with right nested powers. Make A
by bracketing a sequence of five
items in any way. The first item
is y. The other four are

    E_a(x,y),   T_b(x,y),   E_c(y,x),   T_e(y,x)

in any order. For example one may
use them directly as four slots
or as the leaves of a single slot.
Then the entire word comparison
for P x y=x A is decidable uniformly
in A, including two divergent words.

## 1. The high calls

The [two tables](2026-12-14-sole-uniform-exits.md)
are both the matrix with first
row a,b and second row c,e.
Here is a check including the
shapes needed to read the addresses.
In each row call the two blocks
with first variable assigned zero
selected. The second variable
is the high input of level n,
a stack in the ground pass and
a prefixed parameter in the unary
pass.

* Selected E_i gives K(1,n+i)
  or U_{0,n+i}, stripped. Its
  count is two in the ground
  pass at d=1 and one otherwise.
* Selected T_i gives K(n+i+1,0)
  or C_{n+i+1,0}, stripped. Its
  count is one in the ground pass
  and zero in the unary pass.
* An unselected E or T is rigid.
  In the ground calculation the
  square of the high stack in E
  is a prefixed nonstack and acts
  on a nonstack. In T the power
  is a prefixed nonstack acting
  on the high stack. In the unary
  calculation both operators are
  nonstacks acting on nonstacks.
  No zero raises the high input
  in either calculation, so no
  offset is positive in these
  unselected blocks.

Every application of two blocks
or larger nonstack subtrees is
rigid. At the leading y the second
source has zero operator, adding
one prefix to the count of its
operand. The first source uses the
high stack in the ground pass,
giving count one, or a high
nonstack in the unary pass,
giving count zero. These actions
cannot add a positive offset.
Neither can the outside stack
or nonstack layers. This proves
the assertions about the tables.
The two selected block results are
the sole origins of the two maxima
in their row since the exponents
are positive and no intermediate
product within the blocks has
a competing high call.

In the untied case use the original
decision. At a tie the addresses
to the two targets in each row
are singletons at minimum cost.
Indeed in the ground calculation
the path to the only origin in each
column goes directly to the marked
call. No mixed continuation can
reach its score. The same holds
in the unary calculation. Use the
address computation up to the
selected block, with no choice
inside it.

## 2. Five choices suffice here

A necessary condition in [part 1](2026-12-14-sole-uniform-pair-prefix.md)
is equal differences of the right
counts in the two columns. Another
is that in each column the two
addresses agree on their last

    min(5, length of first, length of second)

choices. This follows from suffix
containment in either orientation,
including equality. Both observations
are unchanged on replacing any run
of d m or d f left steps by five left
steps for m,f≥5.

[SoleUniformPair.lean](SoleUniformPair.lean)
computes these observations. Here
is the correspondence.

* Use codes 0,1,2,3 in the displayed
  order of the blocks. The argument
  g selects the ground pass and q
  the second source. The leading y
  is a separate item. depth counts
  the left spine d of A, ending at y.
* The function count is exactly
  the calculation in §1, used only
  on subtrees other than y. In
  enter a zero y gives no choices,
  a high y gives five L preceded
  by R just in the unary pass.
  Otherwise use R followed by d
  times the count in L choices.
  In inside use L for the left
  branch. The requested block
  occurs once so these are precisely
  the [address rules](2026-12-14-sole-uniform-address-paths.md#2-how-to-compute-the-sets).
  addr prepends the same shortened
  run for the second source, with
  initial R just in the unary pass.
* collision tests the two necessary
  conditions. The four theorems
  check their conjunction is false
  in both passes. For each first
  block six enumerates the orders
  of the other three. bracket splits
  by the size 1,2,3,4 of the left
  operand at the root. There are
  5,2,2,5 trees in these groups,
  in all 14 bracketings.

Thus joint deletion applies in
both passes at a tie. Only the
finite calculation on the four
blocks is verified in this file.
No general equivalence between
a computation on truncated address
words and βη is required.
