# Uniform one-letter decisions, including equal growth

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · local research branch from `fe1539aa4405fe7c7e1d8f8b31512c0a38d83f8c`

**Ordinary result.** Given the letter and both words, decide
unrestricted untyped βη conversion of two finite nonempty
application trees on the one letter

    P x y = x A,       A = y V₁ … V_d,       d ≥ 1,

where each V is an arbitrary application tree on x and y and
**no subtree of A is x x or y y**. Equivalently every node
with two leaf children has different children. There is no
normalization assumption. At d=0 the letter η-reduces to the
identity. The one-letter question for unrestricted bodies
[Q005](../research/questions/Q005.md) remains **open**.

**Additional uniform result.**
For **d≥1 and V₁=x** the [decision](2026-12-14-sole-uniform-two.md)
allows arbitrary remaining slots,
including x x, y y and simultaneous
positive ties. It needs no advice.
See the [two-slot review](../reviews/sole-uniform-two.md)
and [longer lists](../reviews/sole-uniform-unary-pump.md)
for the ordinary and Lean scope.

**Arbitrary first argument.**
The [last two slots](2026-12-14-sole-uniform-layer.md)
also suffice when they are x,y in
either order, with all earlier slots
arbitrary at d≥5. At d=4 this proof
requires V₁ to have a nonleaf operator.
One computable bound works for both
stacks and prefixes. See the
[review](../reviews/sole-uniform-layer.md).
The [extension to repetitions](2026-12-14-sole-uniform-repeat.md)
also allows any positive number of
copies of that final leaf, so a
mixed list of leaves after three
arbitrary arguments suffices. See
[review](../reviews/sole-uniform-repeat.md).
With [a projection depending on
the class](2026-12-14-sole-uniform-prefixed.md)
just **two** arbitrary arguments
before that mixed list suffice.
See [review](../reviews/sole-uniform-prefixed.md).
The [remaining short prefix](2026-12-14-sole-uniform-leading.md)
is now covered too. **Any suffix of
leaves containing both variables**
suffices, with no minimum on the
number of preceding arguments.
See [review](../reviews/sole-uniform-leading.md).

**Arbitrary slots after the leaves.**
[Three position tests](2026-12-14-sole-uniform-overlap.md)
allow any number of trailing application
trees when an earlier block supplies
enough overlapping observations.
The joint cutoff still works. Lean
checks the source of high prefixes
and a conditional height contradiction.
See [review](../reviews/sole-uniform-overlap.md).

**No direct leaf required.**
[Observations inside arguments](2026-12-14-sole-uniform-branches.md)
give a further sufficient test. It
admits letters where every V_i is
an application and all four new
layer indices increase equally.
See [review](../reviews/sole-uniform-branches.md).

**Every list of leaves.**
[All orders and multiplicities](2026-12-14-sole-uniform-leaves.md)
are allowed. A short test covers all
lengths from three on. A separate
periodic value handles the two short
cases starting with y. See [review](../reviews/sole-uniform-leaves.md).

**All right combs V at x (y V).**
[The short table](2026-12-14-sole-uniform-brief.md)
and a separate periodic calculation
complete this case. At V=x x
[Lean checks the full decision](SoleUniformCycle.lean)
including open words. For other one-
and two-slot bodies there is a further
sufficient test using four evaluations.
See [review](../reviews/sole-uniform-brief.md).

**All equal pairs or all unlike pairs.**
[The combined theorem](2026-12-14-sole-uniform-double.md)
covers either condition on the bottom
pairs of A, in any number of slots.
The missing short periodic cases
use m+2 phases, including one case
where an inner application really
changes the predecessor calculation.
See [review](../reviews/sole-uniform-double.md).

**A mixture with unbounded equal jumps.**
[The one-slot grammar](2026-12-14-sole-uniform-jumps.md)
allows arbitrary applications among
copies of (x x) (x^s y), and any
numbers of x or y operators above
them. The proof uses the largest
jump in either branch. See
[review](../reviews/sole-uniform-jumps.md).

**A joint test for all remaining slots.**
[First returns](2026-12-14-sole-uniform-exits.md)
give two computable tables. Except
at a specified positive tie they
suffice for a uniform decision.
In particular the only potential
exceptions require both x y and
(y^s x) y for some s≥2. Intermediate
positive pairs, including high
diagonals, are covered by the tables.
See [review](../reviews/sole-uniform-exits.md).

**Resolving a tie by its addresses.**
In a tied pass an additional
[finite test on positions](2026-12-14-sole-uniform-address.md)
settles the infinite family with four
positive exponents there, including
all 19 ties of the first-return sample.
Lean checks the comparison of shortest
paths given the last-visit properties.
See [review](../reviews/sole-uniform-address.md).

**Using both missing symbols.**
[The joint test](2026-12-14-sole-uniform-pair.md)
compares the same prefix set in both
columns. It decides any bracketing
and ordering of the four blocks at
all positive exponents. A common
quadratic part can cancel in the
ground calculation. Lean checks
the finite block cases. See
[review](../reviews/sole-uniform-pair.md).

**Comparisons beside a matched address.**
[The sibling and period tests](2026-12-14-sole-uniform-sibling.md)
give further uniform cases, including
the last example of the joint test.
At first slots y,x equal right
counts in the two minimum paths
suffice even with arbitrary later
slots. See [review](../reviews/sole-uniform-sibling.md).

**Arbitrary first slot before x.**
With d≥3, V₁≠x and V₂=x,
[the run test](2026-12-14-sole-uniform-second-run.md)
excludes a whole interval of possible
shifts. This allows arbitrary paired
trees in two later slots under the
stated conditions on maximum occurrences,
including the first slot (x x) (x x)
from the sibling example. Lean checks
a conditional bound on the size of
the observed argument. See the
[review](../reviews/sole-uniform-second.md).

**Cancelling a long common operator.**
Suppose d≥3, V₂=x and V₁ is a
nonleaf containing x. Then
[(P^g r) s and (P^g r) t](2026-12-14-sole-uniform-terminal.md)
are convertible exactly when s
and t are, for all sufficiently
large g computed from the letter
alone. Open and divergent words
are allowed. This also removes
the reverse d−1 exception of the
preceding test when m≥f+1 or when
the operator of V₁ is a right
comb of x's. See [review](../reviews/sole-uniform-terminal.md).

**An earlier x and a final y.**
The [two finite bounds](2026-12-14-sole-uniform-spaced.md)
now give a uniform decision when
the final slot is y and **any**
earlier slot is x. Arbitrary trees
may separate them. The proof uses
no assumption on either first-return
table. [Lean](SoleUniformSpaced.lean)
checks the conditional argument
excluding two opposing high
observations. See [review](../reviews/sole-uniform-spaced.md).

**Any final y for d≥4.**
[Counting left choices inside
a slot](2026-12-14-sole-uniform-final-y.md)
removes the earlier x requirement.
Every intervening slot may be an
application tree. [Lean](SoleUniformFinalY.lean)
checks the cost bound on finite
trees exposing the prefix labels.
See [review](../reviews/sole-uniform-final-y.md).

**Three slots with final y.**
[The zero exception](2026-12-14-sole-uniform-third.md)
is also settled. The right walk
can continue forever. A periodic
equation excludes the required
large observation. [Lean](SoleUniformThird.lean)
checks the implication on classes.
See [review](../reviews/sole-uniform-third.md).

**Every length with a literal final y.**
[The two-slot case](2026-12-14-sole-uniform-duo.md)
completes the decision for
P x y=x (y V₁ … V_{d−1} y).
Even positive stacks can give
infinite right walks. An index
can be recovered far along such
a walk. [Lean](SoleUniformDuo.lean)
checks the numerical bound under
transition and reading hypotheses.
See [review](../reviews/sole-uniform-duo.md).

**Two right choices.**
[An application B y in the last slot](2026-12-14-sole-uniform-wrap.md)
also works under three finite
syntax tests. A [counterexample](2026-12-14-sole-uniform-wrap-marks.md#3-a-counterexample-without-2)
shows why a direct extension
of the intermediate exclusion
fails. [Lean](SoleUniformWrap.lean)
checks that collision under
the product laws. See [review](../reviews/sole-uniform-wrap.md).

## Which cases need a new argument?

On the main revision the [two-bound theorem](../research/claims/C142.md)
allows two initial x arguments after y. It requires a maximal
unary rise and treats both strict orders and zero second rise.
The positive tie A★=C+G−D>0 can defeat both proposed
intermediate sets, as [A320](../research/approaches/A320.md)
explains. We do not infer inequivalence from that failure.

The [per-letter proof](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/blob/5d1998d83a21c3ca8eff4bd714b25e87add670a6/notes/2026-12-14-sole-boundary.md)
in [439](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/439)
and [447](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/447)
allows the tie and actual rise 0<R≤D. At a proposed boundary
each question is uniformly semidecidable. The largest recurrent
number N of yes answers and a threshold B after which the count
never exceeds N are supplied separately for each letter. Given
N and B, searching for a successful boundary, bounding the
finite proofs there and running the remaining comparison are
effective. That proof gives no uniform choice of N and B.

Here there is a different computable cutoff. No recurrence
question has to be decided. Neither result changes the
[two-letter theorem](../research/claims/C081.md) or its
[binary tape simulation](../research/claims/C084.md).

## How to use the proof

Use [C121](../research/claims/C121.md) to pass in both directions
between βη conversion and weak joinability. Its hypothesis on
the right argument is exactly a y head with a nonempty list.
Every row below has it. Test the tree shape first.

| Case | Decision |
|---|---|
| d≥3, V₁=x | [Positive cut](2026-12-14-sole-uniform.md) with [arbitrary V₂](2026-12-14-sole-uniform-local.md). At R=0 use the [finite argument](2026-12-14-sole-uniform-finite.md). |
| d=2, V₁=x | [Two positions](2026-12-14-sole-uniform-short.md) for a nonleaf V₂. For leaves use [C119](../research/claims/C119.md) or [C122](../research/claims/C122.md). |
| d≥2, V₁ nonleaf | [Whole-tree records](2026-12-14-sole-uniform-mixed.md) and, at its positive tie, [contacts off the left path](2026-12-14-sole-uniform-hidden.md). |
| d=1, V₁=x | [C118](../research/claims/C118.md). |
| d=1, V₁ a nonleaf right comb | [Stack trajectories](2026-12-14-sole-uniform-one.md#3-v-is-a-right-comb) and ground congruence closure. |
| d=1, V₁ not a right comb | Strip outer leaf operators. If what remains is (α β) w with three leaves, use [periodic prefixes](2026-12-14-sole-uniform-periodic.md). Otherwise use [the other stack table](2026-12-14-sole-uniform-one.md#2-v-is-not-a-right-comb) with the whole-tree proof. |

V₁=y is excluded by the first bottom pair y y. A right comb
has only leaves as operators. Determine R by taking the maximum
of zero and u−1 over subtrees (y^u x) y in **all of A**,
where y⁰x=x and y^{u+1}x=y (y^u x). For V₁=x the part outside
the tails contributes at most zero. The right-comb and periodic
rows have their own comparisons.

## Why the algorithm is uniform

* Products compute the two values. Rigid constants K(i,j)
  record an application of two stacks. The cases in the table
  specify the small exceptions, including a periodic prefix
  where counting a finite number of prefixes would give a
  wrong answer. Equality uses a finite common reduct, even
  on divergent inputs.
* In the positive cut, stop K(a,H) for H≥4a, with a computed
  using the heights and sizes in the appropriate row. Long runs
  identify the first literal in an opposing term. Its origin in
  an input or one opening sharply limits the support available
  for the next comparison. This proves separation on projections
  of the inputs, sufficient to omit the stopped equations.
  No assumption that all representatives are small is needed.
* At a nonleaf V₁ the stack may have disappeared from immediate
  observations. At the hard tie both bottom orientations occur.
  A y x contact on a side branch detects it. Left lengths and
  cancellation align the runs, and two groups of consecutive
  distances determine their phase. All window and size bounds
  are explicit. Factorization is used to prove alignment only.
* After this cut the F column can be bounded alone. A ceiling
  on a hypothetical finite proof justifies downward induction.
  The ceiling is never an algorithm input. The same is true for
  unary rules at positive rise. Distances used for comparison
  there terminate by access to a stopped constant. At zero rise
  a [finite table search](2026-12-14-sole-uniform-finite.md#5-computing-an-automaton-uniformly)
  avoids any such premise. It intersects all automata passing
  a decidable closure test. Exact equality is among them.
* In a deterministic stack trajectory follow the explicit cycle
  or progression until the specified finite cut. In the periodic
  case compute the modulus from the letter, use finite comparison
  for auxiliary equality and shorten by decreasing marked length.

The bounds can be very large. The [computations](../experiments/sole_uniform/README.md)
check individual proof obligations. They do not implement
the full decision.

## Checks and limits

[Review of the first cut](../reviews/sole-uniform.md) ·
[local](../reviews/sole-uniform-local.md) ·
[short](../reviews/sole-uniform-short.md) ·
[mixed](../reviews/sole-uniform-mixed.md) ·
[hidden](../reviews/sole-uniform-hidden.md) ·
[one position](../reviews/sole-uniform-one.md) ·
[periodic](../reviews/sole-uniform-periodic.md).

An additional independent reader checked the six-way dispatch
and the proof interfaces together at `f0e9b75c4a7d38cb239b1eb109413559c9c39d4a`.
The reader withdrew an objection to §2 of the mixed argument.
At d=2, V₁=y^u x, V₂=y, the first y in the body contributes
one more application. Thus A=(y^{u+1}x) y and R=u=t.
Direct checks with `Mixed((power("y",u,"x"),"y"))` in
[mixed.py](../experiments/sole_uniform/mixed.py) gave R=1,2,3
and singleton supports F₃,F₅,F₇ in the D opening, respectively.

Lean checks the existing weak transfer, and separately the
[numerical obstruction](../reviews/sole-uniform-lean.md)
and [phase arithmetic](../reviews/sole-uniform-phase.md)
under their stated hypotheses. The complete decision has an
ordinary proof. These local research notes do not change the
shared claims, article or Lean inventory.

### Further extension with V₁=x

[Pure right combs](2026-12-14-sole-uniform-diagonal.md) and
[the second-position extension](2026-12-14-sole-uniform-second-comb.md)
also allow each other V to be an entire pure right comb in
either x or y when V₁=x. The second proof uses a more general
[finite comparison](2026-12-14-sole-uniform-projection.md).
The [review](../reviews/sole-uniform-second-comb.md) distinguishes
a checked observation lemma from these ordinary arguments.

[Arbitrary nesting of y y](2026-12-14-sole-uniform-nested.md)
removes the position and comb requirements for y y,
allowing every V after the first either to avoid x x
or to be an entire pure right comb of x. See the
[review](../reviews/sole-uniform-nested.md) and the
[shortest-path lemma](2026-12-14-sole-uniform-shortest.md).

[Delaying the last layer](2026-12-14-sole-uniform-both.md)
also admits (x x) y and all other trees after the first
x, with a numerical exception at a new simultaneous
positive tie. Its test uses only the small-minimum
positive records and the zero column. The
[review](../reviews/sole-uniform-both.md) covers the
shift from stacks to unary parameters and the longer
path in the [finite comparison](2026-12-14-sole-uniform-spines.md).
At that new tie
[direct jumps](2026-12-14-sole-uniform-direct.md)
with [arbitrary final argument](2026-12-14-sole-uniform-direct-last.md)
suffice when both F maxima occur as whole arguments
at slots e≥3 and f≥4 respectively. See the
[review](../reviews/sole-uniform-direct.md).
[The spacing test](2026-12-14-sole-uniform-spacing.md)
admits either early slot and nested maxima when the
operators on the selected paths are numerical and the
specified alignments fail. It uses [a right-turn bound](2026-12-14-sole-uniform-inherit.md)
to identify the parameter at intermediate matches.
See the [spacing review](../reviews/sole-uniform-spacing.md).
For C>0 the [suffix test](2026-12-14-sole-uniform-suffix.md)
requires disagreement only with a whole list ending
at the later label. That list can actually agree
even when the right children distinguish the paths.
See the [review](../reviews/sole-uniform-suffix.md).
[Arbitrary turns](2026-12-14-sole-uniform-turns.md)
also allow right choices behind nonnumerical operators
under a finite test for competing matches on the
other branch. See the [review](../reviews/sole-uniform-turns.md).
[Two intermediate sets](2026-12-14-sole-uniform-slices.md)
allow **either** maximum in a part without the other.
Each row can use its own maximum or its own turn test.
See the [ordinary and Lean review](../reviews/sole-uniform-slices.md).
At every tie with first argument x, a
[fixed-letter reduction](2026-12-14-sole-uniform-retain.md)
retains finitely many ground equations but still
allows unbounded unary indices. See the
[review of paired propagation](../reviews/sole-uniform-retain.md).
For one fixed tied letter
[exponentially many classes](2026-12-14-sole-uniform-cancel.md)
can be exceptional for cancellation in
a single unary opening. The
[review](../reviews/sole-uniform-cancel.md)
records the scope of the counterexample.
The [required slot](2026-12-14-sole-uniform-slot.md)
settles that particular letter and the last
example in the two-intermediate-set note.
It uses the remaining directions from
the last competing match. See the
[review](../reviews/sole-uniform-slot.md).
[Symbolic observations](2026-12-14-sole-uniform-window.md)
test both children at every candidate
position for all sufficiently large indices.
With fixed offsets the depth needed by this
test [can grow without bound](2026-12-14-sole-uniform-depth.md).
The constructed family nevertheless has a
uniform decision. See the [review and Lean
scope](../reviews/sole-uniform-window.md).
A [single tied letter](2026-12-14-sole-uniform-mirror.md)
even defeats every choice of depth depending
on the full letter. Both [shortest-distance
differences](2026-12-14-sole-uniform-metric.md)
are equal and positive in each application.
A projection whose length grows with the
stage settles this tie. See the [review
and Lean rank bound](../reviews/sole-uniform-mirror.md).

### Testing a variable at a large stack

For d≥3 with V₁=x and all remaining
arguments arbitrary, [one sufficiently
large stack](2026-12-14-sole-uniform-lift.md)
tests **full equality** of two words
with one free variable. The necessary
height is computable from the two words
and the letter. Thus open comparison
with one variable reduces to closed
comparison on that same letter, including
at the tie. The [second part](2026-12-14-sole-uniform-decode.md)
explains how to recover the open words.
See the [ground review](../reviews/sole-uniform-lift.md).
Under a fixed finite ground restriction,
the [unary result](2026-12-14-sole-uniform-unary-lift.md)
also tests full equality at any sufficiently
long prefix on **any** rigid parameter.
It uses [nonreturn](2026-12-14-sole-uniform-unary-return.md)
and [recovery of both operands](2026-12-14-sole-uniform-unary-equal.md).
This strengthens the earlier [finite
observations](2026-12-14-sole-uniform-marker.md).
See the [unary review](../reviews/sole-uniform-unary-lift.md).
The reductions alone do not decide
the remaining comparisons.

### The fixed-letter decision at positive ties

For V₁=x and d≥3, [recognition](2026-12-14-sole-uniform-recognize.md)
identifies the argument at a boundary
match even without a bound on right turns.
[A small presentation on one argument](2026-12-14-sole-uniform-prune.md)
gives one on the fresh rigid argument.
This leaves one question per boundary
symbol. A [single count over all ground
restrictions](2026-12-14-sole-uniform-per-letter.md)
then suffices for the unary step, in
addition to the two ground integers.
This gives a decision for each fixed
letter in this family. See the [review
and checked scope](../reviews/sole-uniform-per-letter.md).

The [ground replacement](2026-12-14-sole-uniform-ground-prune.md)
removes the unknown starting index there.
Both steps together require just
[one count](2026-12-14-sole-uniform-advice.md)
bounded by 2(h+2)+16(h+d+3), where
h is at least one and bounds slot heights.
A sequence of sound total procedures
stabilizes at once for all pairs of words
on the letter, with at most that many
changes. See the [review](../reviews/sole-uniform-advice.md).

The subsequent [fixed ceiling argument](2026-12-14-sole-uniform-lower.md)
and [induction on proofs](2026-12-14-sole-uniform-ground-pump.md)
remove the ground contribution completely.
With the same hypotheses the remaining
count is at most 16(h+d+3). See the
[review](../reviews/sole-uniform-ground-pump.md).

### Eliminating the last count

An ordinary U or Z can still increase
on an argument containing a large
substituted prefix. Give that prefix
[a separate ceiling](2026-12-14-sole-uniform-passive.md).
The [rank comparison](2026-12-14-sole-uniform-unary-rank.md)
and [retention argument](2026-12-14-sole-uniform-unary-move.md)
remove the remaining unary count.
This gives a [uniform decision](2026-12-14-sole-uniform-decision.md)
for V₁=x at d≥3. The earlier counts
are no longer needed in this family.
See the [review](../reviews/sole-uniform-unary-pump.md).

At d=2 [one fewer complete block](2026-12-14-sole-uniform-two-ground.md)
and the [nonstack calculation](2026-12-14-sole-uniform-two.md)
give the remaining first-slot-x cases.
See [review](../reviews/sole-uniform-two.md).

Other first arguments with repeated variables and
bodies outside this y-headed family remain to be treated.
