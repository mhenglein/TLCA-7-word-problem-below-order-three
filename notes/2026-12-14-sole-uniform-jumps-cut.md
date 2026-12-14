# Removing the two highest rules in separate passes

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [products](2026-12-14-sole-uniform-jumps-products.md) · ordinary proof, part 2

Use part 1. Take L there with the
stated input bound. The following
argument works for **every** choice
of steps s, including larger jumps
in side branches. It uses the
[shortest-path observation](2026-12-14-sole-uniform-shortest.md)
at a finite ceiling. Here is the
precise version needed.

## 1. A private symbol at one ceiling

Consider ground or unary rules as
in [the finite lemma](2026-12-14-sole-uniform-spines.md),
also allowing infinitely many names.
Use only finite reductions. Active
names expose J, and any active unary
needed here has a literal nonempty
left J path in its template to the
parameter. An inactive name is free.

Let Z be an active constant or
unary symbol, and B a free constant
or unary symbol, with the following
two properties.

* No rule except Z contains B on
  its right side.
* From Z on a fresh inert rigid
  parameter, or from the constant
  Z, an actual path reaches a B
  root by exposed J choices and
  removal of positive prefixes.

Then on terms without B, deleting
the Z rule preserves every equality.
Parameters of Z may themselves
contain Z.

Indeed the shortest distance to
a B root is an invariant of equality,
allowing infinity. Exposure and
child comparisons follow by common
reducts. Let n>0 be the shortest
length from the formal Z of the
second condition. Substitution
gives such a path on any argument,
since it does not enter the hole.
No B-free term has a shorter path.
Otherwise choose a globally shortest
counterexample. It must pass Z
before reaching B. Until the first
Z, every choice stays B-free, so
the start itself must have root Z.
Follow the path formally. Entering
the original parameter gives a
shorter counterexample starting
at that B-free parameter. Without
entering it one has a shorter
formal path. Both are impossible.
Likewise a length-n path from
B-free syntax requires root Z.

Hence any comparison of B-free
terms with one root Z must have
both roots Z. Now induct on a common
reduct. At Z use identity for the
constant, and for a unary use a
smaller common reduct of the
parameters. If Z survives, take
the parameters directly. Otherwise
take the fixed left path on the
opened sides down to the parameters.
The literal J nodes persist. In
either case the compared parameters
are B-free. At any other common
root take its subcomparisons,
opening the original sides at a
common J when necessary. Their
children are B-free because these
templates do not introduce B.
Reassemble using the retained
rules. This proves the assertion
without assuming the old common
reduct was B-free.

## 2. Preparing root openings

In part 1 K(1,0) may be just
M_t under the stripped prefixes,
when b=0. Substitute M_t everywhere
in that case. Otherwise a binary
step after the initial operators
gives J. Every K rule other than
K(1,0) has a U root by its positive stack
application. Open that root once
to obtain J. This preliminary edit
is used throughout. It preserves
congruence in both directions
by the U equations. For M_j it
exposes the outer j left steps.

These edits respect the bounds in
part 1. In a K rule a U root with
first index zero has second index
at most h+4. Inlining such a root
adds R indices at most h+4+T≤L.
Any other root inlining uses only
bounded positive-stack layers,
with K calls solely at diagonals
and a final layer at n₀ on a rigid
input. It cannot create a large M
or R. All remaining active unary
templates have the stated literal
left paths.

## 3. Ground restriction

At H≥L keep active the K rules
through H in both coordinates,
U through H in the first index,
C through H in the stack index.
Keep all S and unrestricted prefix
counts, including all R. Use free
symbols outside the selection.
In particular only M_j with j≤H
are active.

For H>L take Z=M_H and B=M_{H+T}.
The only rule that can introduce
B is Z. This follows from part 1
with H as bound for stack indices.
The unrestricted unary counts do
not matter. At positive stacks
in a U rule the only ground names
are diagonals. C,S,R introduce no
ground names.

To reach B take the H left steps
from the outer U in M_H. This
gives stripped V at n₀,n_H. Choose
any occurrence of E_T. Follow the
path to it maintaining the stripped
value of the current F.

* At x F this already gives the
  stripped operand.
* At y F take H left steps through
  the U template to the stripped
  operand.
* At F F use the left child for
  the first subtree. For the second
  use the right child and then p
  left steps if the first operand
  had p>0 prefixes. This crosses
  D_p. At p=0 just strip the right
  child if prefixed.

The endpoint is M_{H+T}. This path
does not require opening an inert
constant. By §1 remove M_H for
the input comparison.

Lower all the indicated bounds to
H−1. Indeed from the two inputs
every forward reduction now uses
only those rules. By part 1 at H−1
the only extra ground names that
can occur are M_j with j>H−1, all
already free. This proves retention
at H−1. Since each finite proof
fits some H, descent gives the
same input answer at L as in the
full system.

## 4. Unary restriction

Keep the ground bounds at L. Use
only U_{i,q} with i>0 and q≤L,
and C_{p,j} with p≤L. This is
forward closed from our inputs
even with all R and S available.
Indeed U with positive first index
produces no larger second count
past L, and the possibly larger
R have first index zero. C creates
only smaller C and calls at bounded
counts. The K bounds were checked
in §§2–3.

At a finite ceiling H≥L allow R_p
only through p≤H and keep all S.
For H>L take Z=R_H and B=R_{H+T}.
Part 1 and §2 show that no other
rule can introduce B. To reach
it from Z on a formal parameter u,
start at A(n₀,σ^H u). The initial
y gives a J with right child D_H.
Choose right and follow H left
steps to stripped V. At an inner
y F use this same path to stripped
F. At x F and binary steps use
the unchanged choices of §3.
On arriving at the chosen E_T
we have R_{H+T}(u). Thus §1
removes R_H, giving descent to
L again.

Only S through L can now become
necessary. K edits at first index
zero used counts ≤h+4, and the
remaining S bounds are in part 1.
All inactive occurrences are free
and the finite active rules use
only the indicated bounded indices.
The finite lemma therefore decides
the comparison at L, which by both
passes gives the unrestricted
answer.
