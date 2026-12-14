# Reading a long run without restricting positive pairs

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-spaced-products.md) · ordinary proof, part 2

Use the ground pass of part 1
at fixed ceiling H. Write ≡ for
equality there. As in [stack
lifting](2026-12-14-sole-uniform-lift.md#1-a-symbolic-stack)
use a floor N.

## 1. Expressions

In a plain expression use special
stacks h_c, c≥0, also as right
indices in K and Q. Introduce a
rigid construct R_c(v) on any value,
called raw. Interpret by Φ as

    h_c → n_{N+c},        R_c(v) → H_{N+c}(Φv).

Use ordinary constructors elsewhere.
A product h_c acting on v gives
σ R_c(v). A zero acting on h_c
gives h_{c+1}. Write I_c(v) for
the list using first inputs h_k
for k=c−1 down to zero in that
order, with I₀ the identity.

Products and nonraw exposures
specialize literally by the mixed
product inductions of part 1,
with special inputs treated as
positive stacks and high left
actions immediate. A raw term
whose image is active exposes
the N layers on ΦI_c(v). On a
stack use the actual K rule, on
a nonstack the U₀ exposure on
the remaining layers. In particular
for c>0 the end after the first
N layers is rigid. An inactive
G_{N+c} stays free.

Allow also an extended syntax with

    ΦY(v) = D(–,1,N,Φv)

for plain v. Keep operands of raw
symbols and parameters of Q with
special index plain. Use Y in
ordinary J, prefix and ordinary
unary constructions. The extended
syntax is needed for short walks
through the start of a raw term.
Use Φ′ at floor N−1 with the same
symbols and all the same conventions.

Fix B≥2h+4. In either syntax bound
ordinary stack, K and Q indices
throughout by B, with **no bound**
on special offsets, prefix counts
or other unary labels. A term
without any special forms is pure.
A nonpure nonraw root other than Y
when active exposes with children at the same
bound. For a mixed K or Q this
uses part 1 on a special positive
stack and a low or special input.
No larger ordinary stack is
introduced. Against zero new
ordinary stacks in slots are
through h. Against a positive
low stack they are that stack
or smaller. An ordinary unary
opening acts on an opaque rigid
parameter and copies its contents
without inspecting them. These
same checks show I_c preserves
the plain bound B. A pure root
can increase B by at most h+1.

## 2. Reading the walk

A run H_j on any input, when active,
has the first j−1 complete blocks
of [the second-slot walk](2026-12-14-sole-uniform-second-walk.md#1-the-run).
The first block shows zero at d−2
and none at d−1. The positive
blocks show only their own level
and nonstacks. In a complete
positive block the first occurrence
of its level is at a fixed offset
independent of that level. Indeed
on the positive stack and rigid
second argument only literal x
gives a stack. An image of Y starts
with blocks 1,…,N−2. Here and
below observations mean the stack
index of the actual right child
or a star for a nonstack.

Until the first raw, Y or pure K
on a symbolic left walk, every
stack observation is through B
or at least N. Indeed U takes d
choices to its parameter using
stacks through h. Q,S,Z take one
choice with a nonstack observation.
K(i,h_c), if active, takes di−1
choices to a raw term by part 1.
Its outer layers use low indices
and its inner slots use only
low or high stacks. A literal
J gives its actual right child.
These checks apply also to an
extended expression.

Here are details of the comparison
tests, to specify effective bounds.

* Any fixed finite collection of
  ordinary terms is incompatible
  with sufficiently long runs and
  with Y images at high N. For
  runs use the [one-step freshness
  argument](2026-12-14-sole-uniform-terminal-read.md#1-ground)
  on those terms. Its proof uses
  only V₂=x, V₁≠x and d≥3.
  For Y use freshness already at
  the start, since a compulsory
  zero anywhere before block k
  ends, or d−2 steps later, is
  impossible. These tests also
  work at fixed bounded shifts
  on either side. For an ordinary
  shift include the required finite
  derivatives under full exposure.
  For a shift in a run or Y choose
  k larger than the displacement
  and twice the fixed ordinary
  bounds plus 5. Then the k
  observation is still ahead,
  and a forced zero contradicts
  the long run as before.
* For a proposed run at a bounded
  offset, possibly a bounded number
  of steps before a symbolic start,
  take k above B and the offset
  bound. Its observation n_k
  forces a first event of the
  preceding paragraph within
  d(k+1) plus the displacement
  bound. A pure K from the finite
  list through B has just been
  excluded for sufficiently long
  runs. At a raw event two long
  starts must agree exactly in
  position, by the later compulsory
  zero. In plain syntax this proves
  alignment. In particular no
  positive bounded shift into a
  long run equals a plain image.
* A Y image can agree only with
  another Y in the extended syntax.
  Use the same k test at zero
  displacement, now on Y. A pure
  K fails the fixed test. A first
  raw gives a zero. A first Y at
  a positive offset would have
  its first occurrence of k later
  on the very same walk. No
  earlier positive block there
  can supply k. These checks need
  only the first k+2 full blocks.
  In plain syntax at zero displacement
  the preceding alignment likewise
  separates raw from nonraw. A
  free raw K can only match itself,
  since N>B and no other root
  presents that free symbol.

## 3. An intermediate range

For either syntax compute C>B
such that no image at bound B
agrees with an ordinary K(i,j)
having

    C ≤ max(i,j) ≤ C+h+1.                           (1)

For j>B this follows immediately
from F^i. A stack reached from the
image by F alone always has index
through B or at least N. The proof
is [part 1 §3](2026-12-14-sole-uniform-spaced-products.md#3-ground-bounds)
extended by following the raw and
Y lists to their actual ends. For
raw with positive c the extra layers
also give their actual ends by F.
A free root does not add an
observation. Take N>C+h+1. A free
K in (1) could only agree literally,
already impossible.

Thus we need only i large. The
proposed run starts at zero. Choose
C for the first event test of §2
at bound B with i≥C. In plain
syntax a raw event would have to
align. In extended syntax there
might also be a Y event. Now
**fix** the finite collection in
(1) and its left derivatives through
the first-event bound. Raise N for
the fixed-term exclusions against
both raw and Y events. This proves
(1). In particular we can compare
a pure side at bound B′=C+h+1 to
a nonpure one at B. At matching
exposures the pure children stay
through B′, since only K could
increase that bound. This last use
requires one further increase of
N for the tests of §2 on B′,
without recomputing C.
