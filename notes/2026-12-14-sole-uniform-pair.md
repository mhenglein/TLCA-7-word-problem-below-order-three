# Compare both missing names at a positive tie

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-pair-route.md) · [review](../reviews/sole-uniform-pair.md) · ordinary theorem

**Result.** For P x y=x (y V₁ … V_d)
one can decide unrestricted βη
conversion uniformly in the letter
and the two input words in all cases
of the [first-return procedure](2026-12-14-sole-uniform-exits.md)
and also at ties satisfying the
following extra test. Divergent
inputs are included. The general
one-letter problem is **open**.

At a tied pass of the procedure,
write the two rows of its table
as (a,b),(c,e). Use the same
ceilings m=H+c−a, f=H on the
two families X,Y. Compare their
top symbols P=X_m,Q=Y_f by
minimum addresses to **both**
I=X_{m+a} and D=Y_{f+e}. In
this comparison P denotes the
top symbol of the first family.
Minimize right choices first,
then left choices.

1. For D use the [literal list](2026-12-14-sole-uniform-address-paths.md).
   For I use [the unary calculation](2026-12-14-sole-uniform-pair-unary.md)
   or [the ground calculation](2026-12-14-sole-uniform-pair-ground.md)
   according to the pass. A long
   common suffix can be cancelled
   in the ground pass.
2. Test the [necessary conditions](2026-12-14-sole-uniform-pair-prefix.md#2-simultaneous-necessity)
   for an old expression with another
   root to equal either top symbol.
   The two cost differences must
   be identical. The same prefix
   set must work for **both** pairs
   of minimum languages, allowing
   just the empty prefix in the
   equal-cost case.
3. When any necessary condition
   fails eventually, the test succeeds
   on that pass. Use joint deletion
   with the increased threshold of
   [part 3 §3](2026-12-14-sole-uniform-pair-ground.md#3-cancel-the-shared-part).
   If both passes are settled, use
   [finite support](2026-12-14-sole-uniform-exits-cut.md#5-finite-support)
   and the [finite comparison](2026-12-14-sole-uniform-spines.md)
   as before.

## Consequence

Take the two blocks

    E_i(x,y) = (x x) (x^i y),     T_i(x,y) = (x^{i+1} y) x.

Use E,T and their two interchanges,
each once with its own arbitrary
positive exponent. Bracket these
four items and a leading y in any
way, permuting the four arbitrarily.
**All these bodies A are covered.**
This includes the four-slot example
left by the [single-target test](2026-12-14-sole-uniform-address.md).
See [the proof for all arrangements](2026-12-14-sole-uniform-pair-blocks.md)
and the [Lean case split](SoleUniformPair.lean).

## Exact limit of this test

Consider instead four slots

    y, x, L(x,y), L(y,x),        L(x,y)=E₁(x,y) T₁(x,y).

Both tables are all ones. The added
leading y,x can give no positive
offset on these assignments. At
the second source the first two
slots use n₀ n₀=n₁ acting
on the high input, which gives
a **prefixed** result. Thus the
third slot there has that prefix
to cross, and the fourth is applied
at a rigid operator. At the first
source the first product uses
two high inputs and the second
acts on zero, giving a rigid result.
The four minimum words, each a
singleton in its set, are

| Source | I | D |
|---|---|---|
| first | L R L | L R R L⁴ |
| second, ground | L^{4f} R L | L^{4f} R R L⁴ |
| second, unary | R L^{4f} R L | R L^{4f} R R L⁴ |

For the third and fourth slots
use the block calculation above.
The second source can therefore
match both suffixes with the same
prefix. This is inconclusive.
What happens when a sibling is
examined at the position of that
match?
