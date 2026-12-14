# A shifted stack run cannot be a fresh product

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-second-route.md) · ordinary proof, part 1

Use the [first-return presentation](2026-12-14-sole-uniform-exits-system.md)
in the ground pass at one of its
ties. Require

    d≥3,      V₁≠x,      V₂=x.

Recall h=height A. Put k=2h+3
and assume min(m,f)>k+10. All
unary rules are active. On an
L walk from a rigid value record
at each position the right shape
of the exposed J, keeping stack
indices and using one star for
all nonstacks. Start at position
zero. Equality preserves every
observation. A free ground name
ends the walk.

For g>0 write H_g(v) for the
stripped result of n_g acting
on v. This means K(g,j) at n_j
and U_{g−1,p}(u) at σ^p u. Call
such a start available if its
rule is active. In particular
the case v=n₀ requires checking
the Y ceiling.

## 1. The run

An available H_g(v) with g≥2
starts with g−1 full blocks of
d left choices, at levels l=0
through g−2. Each block is an
A layer on n_l and a rigid z.
In K the latter comes initially
from A on two stacks, which is
rigid for d≥3. In U omit the
last block of the walk for this
assertion. The first layer applied
to a possibly prefixed second input
also gives a rigid result, so all
the claimed blocks use rigid inputs.

Position d−2 in each block shows
n_l by the literal x in slot two.
Indeed z acting on V₁ gives J,
so the next argument is attached
directly. The first block has
no n₀ at position d−1, since
V₁(n₀,z) cannot be n₀. A positive
block contains no n₀ anywhere.
Thus the first block has a zero
at d−2 and there are none from
d−1 through d(g−1)−1.

A U has the extra final block
also displaying its stack level
at position d−2, since even a
prefixed nonstack as second input
gives a rigid result in its first
product. In contrast, a K(g,j)
with j>0 after the g−1 blocks
has A*(n_{g−1},n_j). Its second
slot displays a star. The first
product gives σ times a rigid
term, and the second exposes
a C whose right child is a
nonstack. Its left child is
H_j(V₁(n_{g−1},n_j)), with the
slot evaluated by the prescribed
products. In K(1,j) this last
description starts immediately.

## 2. Before a run

Call a rigid term fresh by the
following conditions just on the
walk down its literal syntax.

* In J(u,v), require u fresh and
  exclude a stack index in the
  interval [k,k+1] on the right.
* At C or S require the argument
  fresh. At U stop with no test.
* At K(i,j) with i>1 stop with
  no test. At K(1,j) require
  j≤h+1 or j>k+1.

From a fresh
term, until a U or a K(i,j) with
i>1 is encountered, the walk
cannot show n_k. Such an encounter
if active forces a zero d−2
choices later by §1, also at U
of first index zero.

For the assertion before the
encounter, C and S have nonstack
right child and proceed to their
argument. At K(1,0) exposure is
a low calculation on two zero
stacks. All stacks in the slots
have index through h, and all
K(1,j) formed use j≤h+1. A
unary root can simply be followed
by its own rule. At K(1,j), j>0,
use §1. Through slot two every
observation is small or large
or a star. Any stack in the slots
is obtained from 0 or j by at
most h zero applications. If
j≤h+1 it is at most 2h+1, and
otherwise it is through h or above
k+1. At H_j after d−1 choices
the next term is U or K with
first index >1, except possibly
at j=1. There the slot used as
operand has stack index at most
h+1 if a stack. This proves the
assertion by following finite
prefixes even through repeated
small names.

In particular, stripped nonstack
subexpression results in the
evaluation on a zero stack and
a stack of index at least min(m,f)
are fresh, in either order.
Indeed every stack there is
through h or at least min(m,f).
In a product of two nonstacks
the left child is the stripped
operator. A positive stack
multiplication uses K or U, a
nonstack on a stack uses J or C,
and a zero stack simply prefixes.
This verifies the conditions
inductively. This use is for the
original evaluations before
opening the names thus obtained.

## 3. Disjointness

For an available H_g(v) with
g>k+8 and any 1≤b≤3d,

    L^b H_g(v) cannot equal a fresh term.                     (1)

From the shifted walk observe
n_k at offset dk+d−2−b. This
offset is positive. An equal fresh
start must have encountered a U
or active K with first index >1
by then, by §2. If the encounter
was at offset a≥0, its compulsory
zero on the original unshifted
walk would occur at

    b+a+d−2 ∈ [d−1, dk+2d−4].

This lies in the zero-free interval
of §1. Inactive names cannot
supply the indicated observations.
This proves (1). This is a second
slot version of the [run alignment
argument](2026-12-14-sole-uniform-spacing.md#size-convention-and-alignment)
and uses no upper bound on the
length of an equality proof.
