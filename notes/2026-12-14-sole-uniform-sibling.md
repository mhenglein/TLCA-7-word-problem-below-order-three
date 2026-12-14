# Tests on the branches beside a shared address

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-sibling-route.md) · [review](../reviews/sole-uniform-sibling.md) · ordinary theorem

**Uniform decision on additional
ties.** For P x y=x (y V₁ … V_d)
use the [first-return procedure](2026-12-14-sole-uniform-exits.md)
including its earlier decisions,
and either of the [one-target](2026-12-14-sole-uniform-address.md)
and [two-target](2026-12-14-sole-uniform-pair.md)
comparisons. At a remaining tied
pass with rows (a,b),(c,e) there
are the following further sufficient
tests. Use m=H+c−a, f=H on the
two boundary families X,Y. The
target here is the free symbol
D=Y_{f+e}.

* [Record both children](2026-12-14-sole-uniform-sibling-words.md)
  at each step of the minimum
  words from X_m and Y_f to D.
  Besides the right child's shape
  include the shortest costs to
  D from each child, truncated at
  the smaller starting cost.
  [Part 1](2026-12-14-sole-uniform-sibling-distance.md)
  gives a formula without expanding
  every copy of an argument. If
  the required decorated suffixes
  cannot match for all sufficiently
  large H, the pass is settled.
  Require the obstruction on
  **every** eventual residue class.
* At initial slots y,x the
  [period test](2026-12-14-sole-uniform-sibling-period.md)
  settles equal numbers of right
  choices in the two minimum
  costs, and one extra right
  choice from Y_f in the unary
  pass. Other slots are arbitrary.
* With just the first slot y,
  [two separated blocks](2026-12-14-sole-uniform-sibling-slots.md)
  suffice under the two stated
  exclusions. This settles the
  final example of the two-target
  comparison. When those blocks
  occupy the last two slots, the
  [first slot itself may have
  arbitrary arguments after y](2026-12-14-sole-uniform-sibling-slots.md#2-any-y-headed-first-slot-at-the-last-two-positions).

In each case the proof rules out
an equality between an old term
rooted at one of the two top
symbols and another old term
with different root. Use [joint
deletion](2026-12-14-sole-uniform-address-transport.md#4-joint-deletion)
and the effective thresholds in
the applicable test. Once each
pass is settled, use the [finite
support and comparison](2026-12-14-sole-uniform-exits-cut.md#5-finite-support)
of the earlier algorithm. Thus
βη conversion of two finite words
is decided without a termination
condition.

The general one-letter question
is **open**. An example for further
study replaces the first slot in
the last example of part 4 by
(x x) (x x). The minimum addresses
and their immediate sibling tests
still align in both passes at the
sampled stage. Is the high right
operand of its innermost delay
distinguishable from the opposing
unselected block?
