# A uniform one-letter decision from the last two arguments

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-layer-route.md) · [review](../reviews/sole-uniform-layer.md)

**Theorem on paper.** Take either order
of x and y in the last two slots of

    P x y = x (y V₁ … V_{d−2} x y)
    P x y = x (y V₁ … V_{d−2} y x).

For d≥5 all preceding arguments are
arbitrary application trees on x,y.
For d=4 require V₁ to contain an
application with a nonleaf operator.
Given this letter and any two finite
nonempty application trees on P,
untyped βη conversion of the translations
is decidable, including two divergent
inputs. No relative growth test or
advice depending on P is required.

For example one may start the list
with y and include both x x and y y.
This goes beyond [the previous
decisions](2026-12-14-sole-uniform-guide.md).
There is a single effective bound for
stack and prefix growth together.

## Decision

1. Let h be the height of the whole
   argument of the initial x, leaves
   of height zero. In [the layer
   presentation](2026-12-14-sole-uniform-layer-values.md)
   evaluate both inputs. Its exactness
   uses [C121](../research/claims/C121.md).
   Let m be the largest stack index
   or nonstack prefix count anywhere
   in those two values.
2. Set w=h+2 and compute

       H₀=max(m, w+h+9+(w+2)) + 4w+1.

   Whenever the values are equal,
   a common reduct can be reached
   within levels H₀+h.
3. Translate the two values by
   [the finite construction](2026-12-14-sole-uniform-layer-finite.md).
   Activate all four families of
   constants and unary rules there
   through index H₀+2h+1. Use the
   [finite comparison](2026-12-14-sole-uniform-spines.md)
   and return its answer. Each bounded
   proof translates, and even with
   the free names the resulting
   equality is sound for the original
   values.

## Why the bound works

A layer B(a,b) can be left unopened
or exposed. In both forms two
projections recover a and b as
literal subterms. This is the reason
for the last two slots. For example
with d=4,V₁=y,V₂=x at a=b=n₀ the
penultimate projection fails. A
shorter spine needs its own argument.

At a large stack or a long prefix
on any rigid argument, products
encode a list of layers. The first
argument counts up along the second.
A [recovery proof](2026-12-14-sole-uniform-layer-reflect.md)
uses these observations to separate
the large input from ordinary terms.
A hidden occurrence in a left child
can still be detected, even if that
application also has a layer presentation.

At an ordinary ceiling H ask whether
a layer on zero and a value within
a short band has an explicit application
representative within the bound.
Treat both positions and both kinds
of value. For the variable rigid
argument it suffices to ask about
one fresh constant. The 4w questions
have decreasing success sets as the
band rises. An interval of 4w+1
steps contains two equal consecutive
sets. The procedure never needs to
identify that pair.

Such a pair permits lowering H+1
to H for the input comparison.
This uses [rank on proofs](2026-12-14-sole-uniform-layer-ceiling.md)
on classes for H and [simultaneous
induction](2026-12-14-sole-uniform-layer-retain.md)
for the two representations.
In particular this works for every
H≥H₀. Every positive proof is finite,
which gives the stated bound.

Lean checks [separation and nonreturn](SoleUniformLayer.lean)
under structural hypotheses on classes.
The cutoff and full decision have
ordinary proofs. The [general
one-letter question](../research/questions/Q005.md)
is **open**. Can we still recover both
arguments if a later argument repeats
a previous one or hides it in a larger
tree?
