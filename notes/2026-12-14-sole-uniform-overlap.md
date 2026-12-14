# Arbitrary arguments after the observed inputs

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-overlap-route.md) · [review](../reviews/sole-uniform-overlap.md)

**Ordinary decision theorem.** Take
one letter P x y=x A with A=y V₁ … V_d.
If the [three finite position tests](2026-12-14-sole-uniform-overlap-positions.md#1-reading-the-letter)
pass, βη conversion on all finite
nonempty trees of P is decidable
uniformly in the letter. This includes
two divergent inputs. No growth
or normalization test is required.

For example start with any three
arguments after y. Add the following
individual leaves in written order,
where an exponent here means that
many successive arguments.

    y, x^(r+1), y, x^r, y, x

Then append **any r further arguments**
for any r≥1. All these letters pass.
The number and size of applications
after the last observed x and y
can be arbitrarily large. At r=1
this is y,x,x,y,x,y,x before the
last arbitrary argument. The tests
also allow holes among the observations.

The [layer algorithm](2026-12-14-sole-uniform-layer.md#decision)
applies with its original bound.
For clarity, here are the operations.

1. Evaluate both words by the finite
   [ordinary products](2026-12-14-sole-uniform-layer-values.md#1-the-ordinary-syntax).
   Let m₀ bound every stack index
   and nonstack prefix count there.
   Put h=height A, w=h+2.
2. Compute H₀=max(m₀,w+h+9+(w+2))+4w+1.
   Compile with the [four families](2026-12-14-sole-uniform-layer-finite.md)
   through H₀+2h+1 and run [the finite
   comparison](2026-12-14-sole-uniform-spines.md).
   The equivalence with βη again
   uses [C121](../research/claims/C121.md).

## Why the last slots can be arbitrary

When another layer appears earlier
on the left path, compare the two
rows of leaf positions. At the shifts
specified in [part 1](2026-12-14-sole-uniform-overlap-positions.md)
three different pairs force all four
inputs to agree. There is then a
literal input available even if an
attempt to follow the original position
would have computed an arbitrarily
large expression. This also works
for the rank of a proof passing
through different presentations.

The obstruction with a high prefix
is a list image on the parameter r
inside that path. The rest of the
path would recover both inputs as
strictly smaller terms than r.
But the opposing slot would contain
a high prefix on r. Every such
prefix in a computed slot has its
body already inside one input.
[Part 2](2026-12-14-sole-uniform-overlap-images.md)
gives the exclusion and reflection.
[Lean](SoleUniformOverlap.lean)
checks prefix origin and the height
contradiction under the two size
and observation hypotheses.
[Part 3](2026-12-14-sole-uniform-overlap-cut.md)
deduces the same computable bound
with just four types of question.

The general [one-letter question](../research/questions/Q005.md)
is **open**. Can one handle a single
occurrence of each observed leaf
followed by an arbitrary slot?
