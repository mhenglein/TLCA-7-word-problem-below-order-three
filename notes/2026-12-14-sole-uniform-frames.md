# Finite comparison with ground side branches

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · ordinary proof

This extends [the finite comparison](2026-12-14-sole-uniform-finite.md#2-descriptions-and-their-finite-operations).
Unary definitions may now supply their own ground constants,
and some unary names may be free. Use a finite list of rules
on the same sorts. A rigid value has root J, a constant, or a
unary name on a rigid parameter. The other values are stacks
and positive prefixes on rigid values. An active constant
opens to a given ground J. An active unary name on a rigid
parameter p opens to a given J with left child p. The rules
apply by substitution and in every context. Inactive constants
and free unary names have no rule. Write ≈ for the congruence.

Let π be left child at J or an active constant after opening,
parameter at **every** unary name, undefined at an inactive
constant. Free unary names compare only with the same free name
and then by parameter. The usual parallel diamond argument gives
finite common reducts and projection. Indeed the rules have
disjoint root patterns. Reductions in a parameter commute with
a root opening by repeating them in every copy. In particular
π preserves equality, including definedness.

**Hypothesis.** Every rigid subterm containing p in any formal
unary opening reaches p by π. Test this syntactically by using
a fresh inert p. Until p, π moves to a literal subterm. No
condition is imposed on the location of constants in a ground
subterm. Under this hypothesis equality of ground values is
decidable uniformly in the finite list and both inputs.

## 1. The two kinds of suffix

Restrict to the constants, stack labels and unary names
occurring in the finite list or the two inputs. Reducts
introduce no others. Include as rigid bases B all these
constants, all rigid subterms
of the inputs and all ground rigid subterms of rule templates.
This includes the ground constant definitions and any ground
parts of unary templates. B is finite and closed under defined
π. A frame is a proper rigid context on p, meaning one that
contains p and differs from p. Take as frames each unary symbol
on p and each such subterm in the unary templates. Their proper
π derivatives are included. Rigid descriptions are words of
frames ending with a base. The length of a frame counts π
steps to p. Lengths add under composition.

Call a context admissible when each of its rigid subterms
containing p satisfies the hypothesis and each of its ground
rigid subterms is in B. Frames are admissible and compositions
preserve admissibility. At a nonground rigid root, the
parameter of a name and both children of an exposed J are
again admissible. A new ground rigid subterm there can only
come from a template itself or from inside the old parameter.
For a ground base the exposed children can be more general
descriptions. For instance, opening a unary root on a ground
parameter can put a new frame on that parameter.

Let v be a rigid description unequal to every base. No
nonground admissible rigid C[v] is equal to a base. Otherwise
projecting by its length would equate v to a base. Also
v ≉ C[v] if C is a frame or any proper admissible context.
After one length of π steps this would give π^ℓ v≈v, hence
arbitrarily long such returns. Every sufficiently long defined
π path from the description stays in B.

## 2. Cancellation

For this v and all admissible value contexts C,D,

    C[v] ≈ D[v]   iff   C[p] ≈ D[p].

On the right use the **same** rules with the fresh inert
constant p added. Substitution proves sufficiency. For
necessity induct on the size of a common reduct. Literal
stacks and matching prefixes are immediate or descend.
At rigid sort two ground sides already give the conclusion.
Just one ground side is impossible by §1. There is thus no
need to expose an arbitrary ground base in this induction.
For two nonground sides with one bare p, the other is p by
§1. At proper contexts, a retained unary name including a
free one gives a smaller comparison of the parameters. At a
J reduct use the two smaller comparisons of the exposed
children, repeating reductions after any opening. Each
context used here is admissible by §1. No other reduct root
is possible. Restore the equations over p by congruence.

## 3. Effective recognition

Use [§§4–5 of the finite argument](2026-12-14-sole-uniform-finite.md#4-existence-of-a-regular-equality-relation)
with π for L. Each successive tag of a frame represents one
π step. Read a padded pair of descriptions. The backward
annotation of a suffix is still the set of equivalent bases.
For a residual frame Γ of length n on u and base b, require
πⁿb defined, equivalent to u and Γ[πⁿb]≈b. Otherwise at two
residual frames Γ,Δ with n≤ℓ(Δ), put T=πⁿΔ. Test

    Γ[u] ≈ Δ[v]  iff  u ≈ T[v]   and   Γ[T[v]] ≈ Δ[v].

The second test substitutes a base from the annotation of v
or uses §2. This uses only the finitely many table entries
of the earlier argument. The first test advances exactly n
tags on both tracks. Thus the same deterministic annotation
and bounded lookahead construction given any Boolean table
still applies.

For each proposed relation check closure under identical
constants, matching unary names with related parameters
**including free names**, and roots with J exposures and
related respective children. A child operation on a fixed
leading symbol produces a fixed prefix count on a fixed
word of frames followed by the old suffix, or a fixed ground
description including the possibility of a stack. Indeed a
nonground subterm of a unary template is represented using
its frame or bare hole. A ground rigid subterm is a base.
For a name on an inner frame the parameter word is prepended
before using the template. For a base the same calculation
uses its fixed parameter or definition. Consequently each
violation test is regular, including when one track ignores
its input suffix and supplies a ground word. Reject tables
with a violation. Every passing relation contains all true
pairs by induction on common reduct size. The true table
itself passes and gives exact equality. Intersecting all
passing relations decides every input pair.

Only finitely many stack labels in the rules and inputs
are needed. Prefix counts of arbitrary values need no
numerical bound. This argument neither computes a canonical
factorization nor assumes that every value reaches an inert
constant. If a template can carry its hole in a rigid term
whose principal path instead reaches ground, §1 need not
apply. That situation is outside this lemma.
