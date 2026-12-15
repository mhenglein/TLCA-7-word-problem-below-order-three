# The first x at a middle collision

15 December 2026 · [theorem and notation](2026-12-15-sole-intact.md#2-the-position-of-a-hit) · ordinary proof

Suppose d=2t and the opposing small representative on the
last layer has root M at position t. The last first input a
is n_{n−1} on ground or σ^{n−1}r in the unary list. In both
cases V_t=y and

    P_t(a,v) ∼ M,       v ∼ P_t(n₀,b),       F v ∼ b,             (1)
    V_k*(a,v) ∼ V_{t+k}*(n₀,b)      for 1 ≤ k < t.              (2)

In (2) take t−k left choices and one right. On the marked
side t+k≥3, so that operand is attached directly. On the
list side v is rigid. In (1) the marked position t=2 on
ground is already impossible since its F is a delay.
The following test requires no small representative of v.

## 1. Two special levels

Put p=n−1, c=j−p. In particular c>2h+5 by the margins.
Use the [ground plain syntax](2026-12-14-sole-uniform-spaced-ground-read.md#1-expressions)
or the [unary extra syntax](2026-12-14-sole-uniform-spaced-unary-system.md#1-two-systems)
at floor p. Thus a is h₀. A symbol h_e means n_{p+e}
on ground and σ^{p+e}r in the unary system.

In the unary case first identify s ∼ r. Indeed at floor p
the original expression for v has all special offsets
increased by one, preserving its image. This reindexing
means **rebuilding the same expression** with the indices
of h, W, R and T increased, without opening any raw.
P_t(h₀,v) on this expression still has ordinary levels
through 6G in fixed-ceiling use or a₀=6g in ranked use.
Both inputs are nonstacks and the rigid v is opaque. The
[mark recognition lemma](2026-12-14-sole-uniform-spaced-unary-read.md#4-recognizing-a-mark)
with the [revised tests](2026-12-14-sole-uniform-final-y-retention.md#2-reading-presentations)
therefore applies at p. The mark indices are still above all
required thresholds. The actual d left choices give the
identification, also before collapse. Only the necessary
test here uses this smaller floor.

So for (2) we may put b=h_c and replace v by P_t(n₀,h_c)
on the left. These replacements are modulo ∼. Products at
the given sorts respect equality, since the input rigid
parts enter as opaque parameters. The initial marked
expressions on the right and the replacement for v involve
only special indices ≥c. Until a raw is reached, this
remains true on the right.

Here are the bounds used below.

* On ground one can form these high expressions first at
  floor j. Prior to a raw, nonraw exposures specialize
  literally. An ordinary exposure increases the ordinary
  bound by at most h+1 even at a pure term. Ordinary
  indices from the initial assignment are through 2h+4.
  For the next h+2 choices use the enlarged bound in the
  [algorithm](2026-12-15-sole-intact.md#algorithm-and-scope-of-the-change).
  Reinterpreting the high symbols at p adds c to their
  offsets. Products with a high stack either return it,
  increase it, use a high right index, or record its
  left action as a raw. In particular an active mixed K
  with high right index does not decrease that index
  before a raw. An inactive name cannot face a J.
* In the unary system products at n₀,h_c give only low
  ordinary levels by the W calculation. Before a raw,
  special additions increase offsets, special actions
  give R or T, and W opens on its own high input.
  Ordinary exposures preserve the special indices in
  the parameter. The [short-path bound](2026-12-14-sole-uniform-final-y-prefix.md#3-the-cost-of-testing-a-parameter)
  for at most 2h+6 right walks suffices through h+2
  choices. In particular all the nonraw positions used
  here fit O_{a₀+2g} at the working scale, using G in
  place of g for the fixed-ceiling proof.

At floor p in these bounds a stripped active raw cannot
equal a nonraw rigid expression. On ground use
[plain alignment](2026-12-14-sole-uniform-final-y-ground.md#3-alignment-and-retention)
at zero displacement. In the unary pass use
[the action exclusion](2026-12-14-sole-uniform-final-y-opposed.md#2-before-the-slot).
Here the raw has level at least p. These are necessary
conditions on equality. Inactive rigid names with no J
exposure cannot equal an exposed term either.

## 2. Following the first x

Suppose V_k in (2) contains x. Descend to its first occurrence
from the left, comparing actual projections in (2) and
stripping equal ordinary prefixes. Use the following rules
on the left, where the assignment is h₀ and rigid v.

* At a literal x read h₀ before stripping. If x is the operator
  of the current application, stop there at the stripped raw R₀(D), with operand D a subtree
  value. On ground the result has one prefix. A unary x x
  gives T₀ with operand h₀.
* If the operator contains x and is a nonleaf, take L to
  its stripped value. Indeed every nonleaf here is a
  nonstack. On ground its count is at most one and L works
  also at Q. On two unary nonstacks every nonleaf is rigid.
* If only the operand contains x, the operator uses only
  rigid v and is rigid. Take F directly.

All ancestors before the indicated stops are nonraw after
stripping. In particular, when the ground operator has
count one, the enclosing product is J or Q, whose left
child is the stripped operator itself. No delayed right
operand has to be searched. These paths have length at
most h. A raw on the right cannot intervene earlier by §1.
A bare h₀ at the stop cannot match, since the right uses
only low ordinary indices or counts and special ones at
least c. In the remaining case the right must be a raw
of offset e≥c. The left R₀ is active. On ground its operand
is a nonstack or n_p, with K(p,p) active in the latter case.
In the unary case it acts on a nonstack. Thus the right
action must also expose.

Use the once-stripped ground result, or take F on the unary action.
Take 2p consecutive rights on the two lists. The left now
gives D. The right gives e more layers on some operand,
with first inputs

    h₀, h₁, …, h_{e−1}       from outside to inside.

This order follows directly by taking the suffix of the
actual delay from p through p+e−1. It includes the square
case. The symbolic expression for this suffix has the
same ordinary bound by the I calculation in the two
systems. The gap ≥c is no longer asserted inside the suffix.

Follow stripped left children in D for at most h steps.
At a leaf one reaches h₀ or v. At a literal x operator one
reaches a stripped raw of offset zero. At every other
product its nonstack operator supplies the next stripped
left child. These exhaust the possibilities.

On the opposing suffix every one of these positions lies
in a block of index u≤h with another complete layer still
to come, since e>2h+5. Its second input is rigid. Each
position is a literal nonraw J at floor p, including the
first product. Its F cannot give b. On ground the only
possible stack in a slot is n_{p+u}, and on two nonstacks
the only possible positive count is p+u. The last slot
itself gives a rigid J. Thus h₀ fails by sort, v by F in
(1), and the stripped raw by §1. This contradiction proves

    V₁,…,V_t contain no x.                                      (3)

The last slot in (3) was already y. The comparison used
no claim that arbitrary products preserve the minimum
special offset after a raw is opened.

## 3. Transport at the original floor

Return to n. By (3) the entire P_t(a,v) uses only v and
literal J nodes. It is the image of a symbolic expression
at the **original** bound for v. Its shifted image has t
literal left choices to the shifted v. Compare this whole
expression with the symbolic mark.

* On ground use K(1,h_{j−n}). At H use
  [equality lowering](2026-12-14-sole-uniform-spaced-ground-lower.md#2-equality).
  At ranked comparisons use [statement 1](2026-12-14-sole-uniform-spaced-ground.md#2-two-images)
  on the proof at the hit, obtained by the left choices.
* In the unary system use W_{j−n}. At H apply mark
  recognition at n and [fixed-ceiling reflection](2026-12-14-sole-uniform-spaced-unary-transfer.md#1-a-fixed-ceiling)
  with the common parameter. At ranked comparisons both
  r and the opposing mark parameter s are small. Use the
  [marked-opponent argument](2026-12-14-sole-uniform-spaced-unary.md#2-meeting-a-mark)
  at n. Its d actual left choices and statement 3 at
  smaller rank give r ≡ s, so it uses statement 1 against
  the mark on r. Equality at H+1 alone would not justify
  this replacement of the old class.

The shifted expression therefore agrees at H with E_{j−1}
or U_{j−1}(z). Take t left choices **now**. The shifted v
agrees with P_t(n₀,b′), for b′=n_{j−1} or σ^{j−1}z.
By (3) this uses only copies of b′. In the ground case
no zero stack is present. Products of these positive
stacks and nonstacks use measured indices through
max(j−1,h+1) by the [mixed product bound](2026-12-14-sole-uniform-spaced-products.md#3-ground-bounds).
In the unary case products of two nonstacks add no U,Z
labels. Both expressions are in T_{i−1}.

This supplies the shortened end without a smallness premise
on the hidden argument at the original hit. Only the
two-image assertion was used to shift the intact mark.
