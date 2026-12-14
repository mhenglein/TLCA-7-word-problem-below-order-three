# What happens at a diagonal?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · base `de5c6c1d99a6f110a16c37862e628704e510ccb6` · route for testing

Take P x y=x (y x V₂ … V_d), d≥2. Try arguments which
either have no x x or y y, or are pure right combs x^u x
with u≥1, as entire arguments. This extends the
[mixed decision](2026-12-14-sole-uniform-guide.md).
K(t,t) now appears while applying n_{t+1} to a nonstack.
The old lower bound on all literal sizes after one opening,
preservation of support by unary rules, and distance as a
sum of positive frame weights can all fail.

1. Try lexicographic induction on maximum then sum of
   prefix counts at two nonstacks. In a mixed product
   new literals should all be diagonal. In an application
   with a rigid hole each subterm containing the hole
   should reach it by following left children or parameters.
   At zero a pure right comb gives a small numeral.
2. Extend the [local trace proof](2026-12-14-sole-uniform-local.md)
   by allowing small single numerals. Force early contact
   with a literal. If it is unbalanced its only possible
   source is still an opening with positive assignments.
   Discard diagonals from the support inference.
3. In the full system follow a selected x y in a mixed
   tail. Each rigid vertex on a suitable route should
   reach an unbalanced literal first on the left. On the
   other side an off-diagonal literal has the old reverse
   extraction obstruction. For a diagonal instead project
   left until the selected side reaches its first literal.
   A left path from a diagonal should never reach any
   significantly unbalanced positive pair. Apply extraction
   to the selected side to rule out a match.
4. After bounding F, bound Q indices and diagonal constants
   together. The path used to cut high Z should introduce
   no new K, even though general Q's can introduce them.
   Restrict distance additivity to the former path. Treat
   marked Z as free unary symbols. Extend the finite
   automaton proof to allow ground siblings and free names.
5. Test constants, projections on selected occurrences,
   small numerals, unary bounds, contractions and divergent
   controls. Obtain independent review. The general
   [one-letter question](../research/questions/Q005.md)
   is open.

### A second test, before implementation

A separate product analysis suggests adding pure combs
y^u y after position two. At the bottom of such a comb on
a prefixed nonstack σ^q r, put a name for its self-product
instead of making the call. Give the name an equation by
the ordinary product on two copies. The new indices need
a separate bound. For example x (y x) can introduce the
next larger self-product even when R=0. Test the Z cut
while leaving self-products unbounded, then use the
largest index in the remaining finite definitions. The
new rule should introduce no still higher index. This
uses no test of equality between the two operands of an
arbitrary product.
