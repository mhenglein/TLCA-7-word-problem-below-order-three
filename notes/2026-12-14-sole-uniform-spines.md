# A parameter at the end of a longer left path

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](2026-12-14-sole-uniform-both-route.md) · ordinary proof for review

**Finite lemma.** Use the sorts, constant rules and free
names of [the projection lemma](2026-12-14-sole-uniform-projection.md).
Allow an active unary rule

    U(p) → J(L(p),R(p))

whose template has a left path to p. Precisely, starting
from the right side of the rule, at each J take the left
child, at each **free** unary name take the parameter.
Require that this syntactic path ends at p. The R and
other right children are arbitrary well-sorted expressions.
The congruence on any two ground values is decidable
uniformly in this finite syntax.

One may also allow an active unary V with a direct opening
V(p) → J(p,T(p)) along that path. Replace a use V(c) there
by J(c,T(c)), keeping V's own rule unchanged. Only finitely
many such replacements are needed since each edit continues
the path in c. Either form of the edited rule follows from
the other and the unchanged rules. This does not require
normalizing T(c). Apply the lemma to the edited system.

## 1. Base classes

Let an ordinary left step λ on rigid terms take the
parameter at a free unary name, or the exposed left
child otherwise. Stop at inert constants. Let b_U be
the positive number of these steps from U(p) to p in
the template, counting the first choice at the root.
A free unary name has b_U=1. Put b=max({1}∪{b_U}).
The template condition implies that these steps work
unchanged after substitution up to reaching the
argument. They are invariant on equality classes by
common reducts as in the projection lemma.

Keep D and π of [§1 there](2026-12-14-sole-uniform-projection.md#1-defining-a-projection-on-actual-classes).
Thus D contains each ground left child of a J in a
unary template with p only on the right. At an exposed
J with left child equivalent to a member of D and
nonstack right child, π goes to the stripped right.
In every other case use λ. Definedness and destination
class are invariant.

Compute the finite set D′ of all defined λ^i d for
d∈D and 0≤i≤b. Let B₀ contain all constants and all
rigid subterms of

* the inputs, the constant openings and D′,
* the ground subterms of unary templates,
* the entire unary templates instantiated on each
  argument in D′.

All these are literal terms. Use a larger finite set B
by also including, for each u∈B₀ and unary name U,
the residuals λ^i U(u) for 0<i<b_U. There is **no**
iteration of this enlargement. Call a class meeting B
a base class.

To see closure under π, first follow U(v) on an
arbitrary argument v. Until the first deviation from
λ, we visit the successive residuals on v. Suppose the
first deviation occurs at step i+1, 0≤i<b_U. Then the
left child at this choice is equivalent to a d∈D. It
reaches v by b_U−i−1 further λ steps. Thus

    v ≈ λ^{b_U−i−1} d ∈ D′.

The stripped right child chosen by π is equivalent to
a rigid subterm of the template instantiated at this
representative. It therefore belongs to a base class.
The same implication holds at **any** deviating step
starting inside the listed residuals.

At a literal J in B₀ both possible children, after
stripping a nonstack, belong to B₀. At an active
constant use its opening. At a unary name in B₀
the parameter is in B₀, and the intermediate residuals
are in B. Consequently the base classes are closed
under π. More generally, from a ground rigid v,
within at most b times its node count, π must reach
a base class or stop. Indeed each literal J step
chooses a proper subterm, each constant is a base,
and each name goes in at most b steps to its
parameter or to a base class.

## 2. Syntactic paths and comparison

Use the same admissible contexts as in
[§2 of the projection lemma](2026-12-14-sole-uniform-projection.md#2-the-path-on-a-nonbase-parameter),
with the new B. For a nonground rigid context,
keep the path at J toward the parameter occurrence
on the left when possible, otherwise toward the
stripped right. At a name count **all b_U steps**
through its prescribed path before continuing into
its argument. This gives an additive length ℓ.
The steps can be computed from the template. The
intermediate residuals use subterms of the template
on the same argument. Every template still has the
required condition on ground siblings with p on the
right. Composition of nonground admissible contexts
and exposure at a nonground root preserve it.

For every nonbase argument v, each nonground admissible
rigid context gives a nonbase class and the whole
prescribed path agrees with π. At J the assertion
follows as before by induction on the context. At
a unary symbol the argument given by induction is
nonbase, so the deviation test of §1 cannot succeed
at **any** of the b_U choices. All intermediate
classes are nonbase by closure, since the endpoint
is nonbase. This proves the assertion. Hence a
proper such context cannot fix v modulo equality,
by the node bound in §1. The cancellation proof
with one shared nonbase parameter follows unchanged
by induction on a common reduct, using corresponding
children at a J reduct and parameters at a retained
unary root.

Take as frames all U(p) and the nonground rigid
subterms of unary templates other than p. Their
path residuals may now be **words of frames**.
At a J go into the selected child. At a unary
frame U(c) the next residual is the left child
of its template on c, or just c at a free name.
The template left path has only J and free unary
steps after that choice. All the needed pieces
are therefore frames or p. To avoid any dependence
on recursive factorizations, use the following
finite encoding.

* For each original frame Γ compute its ℓ(Γ)
  consecutive residual contexts, starting with Γ
  and omitting the final p. Use these as tags.
  Every residual is admissible. Each remaining
  length is the number of tags through the end
  of that frame.
* The alphabet for ground ends need only contain
  constants, rigid input and constant-opening
  subterms and the ground rigid subterms of unary
  templates. These are in B₀. Use the larger B
  for the **annotations and finite truth tables**
  only. A listed residual on a base argument need
  never serve as a ground end.

The synchronized comparison of
[§§3–4](2026-12-14-sole-uniform-projection.md#3-comparing-descriptions)
now applies. For the shorter residual C on u and
longer E on v, with both u and v nonbase, take
ℓ(C) steps in E to the residual T. The comparison
is equivalent to u≈T[v] together with the finite
formal test C[T[p]]≈E[p]. All residual tags and
formal test pairs are effectively listed. At a stop
use the finite set of B and every listed residual
on B, and replace the node bound there by **b times**
the maximum node count in this set. Backwards
annotations at a residual use that residual's finite
test table with the suffix **after its original frame**.
Thus distinct possible segmentations of a composed
context cause no ambiguity.

At full frame boundaries each unary parameter and
each child of an exposed J is ground or described
by prepending a fixed string of frames to the
remaining suffix, with the usual outer sort tests.
This includes a unary subterm U(c) whose exposed
child uses a template on c. For a ground end with
such a root its parameter is a smaller ground end.
Hence the same effective closure checks pass to
regular languages of violations. Intersecting the
passing relations gives precisely equality, by
[§5](2026-12-14-sole-uniform-projection.md#5-removing-the-table).
This proves the finite lemma. No equality test on D
or B is assumed in the algorithm.

This statement concerns active names with the
prescribed paths. For example a rule with a ground
left child at its root and no parameter occurrence
there does not satisfy the hypothesis.
