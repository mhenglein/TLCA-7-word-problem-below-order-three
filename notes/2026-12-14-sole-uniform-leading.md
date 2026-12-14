# A final list containing both leaves suffices

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-leading-route.md) · [review](../reviews/sole-uniform-leading.md)

**Ordinary theorem.** Given

    P x y = x (y V₁ … V_d)

and two finite nonempty application
trees on P, decide untyped βη
conversion if some suffix of the V
consists of leaves and contains both
x and y. All earlier slots can be
arbitrary trees on x,y. The procedure
is uniform in P, with no normalization
or growth hypothesis.

Take the last run of s≥1 equal
leaves f, the preceding leaf e,
and k=d−s−1 earlier slots. Use the
following decisions.

* At k≥2 use [the preceding theorem](2026-12-14-sole-uniform-prefixed.md).
  At k=0 use [leaf lists](2026-12-14-sole-uniform-leaves.md).
* At k=1 put V=V₁. If V is a leaf
  again use leaf lists. If it is a
  longer right comb the whole A=y V e f … f
  has exactly one application with
  both children leaves. When they
  are equal use [the four evaluations](2026-12-14-sole-uniform-leaves-bounded.md#3-a-class-of-passing-examples).
  When they differ use [the whole-tree
  proof](2026-12-14-sole-uniform-mixed.md)
  with just one mixed orientation.
* Otherwise V contains a nonleaf
  operator. Use [the layer algorithm](2026-12-14-sole-uniform-layer.md#decision)
  with the larger cutoff

      H₀ = max(m,w+2h+9+(w+2)) + 4w+1,

  with h the height of A, w=h+2 and
  m bounding all levels in the two
  evaluated words. Use the finite
  selection through H₀+2h+1.

In the last case we prove that a
layer determines both inputs.
With [final y](2026-12-14-sole-uniform-leading-inject.md)
we can need a variable number of
right choices. Distinct counts would
put a rigid term into an argument
which can then recover that term
by strictly decreasing observations.
With [final x](2026-12-14-sole-uniform-leading-reverse.md)
a positive stack can hide in another
layer with that same stack. It is
still present in every representative.
[The joint bound](2026-12-14-sole-uniform-leading-project.md)
handles both phenomena, including
an arbitrary rigid parameter in the
prefix comparison. Which choices
work may depend on an equality
class. Only the bound and finite
decision are computed.

All three reductions use [C121](../research/claims/C121.md)
where applicable to pass between
weak equality and βη, including
divergent inputs. The [general
question](../research/questions/Q005.md)
remains **open**. Can a last argument
which itself is an application still
supply the necessary observations?
