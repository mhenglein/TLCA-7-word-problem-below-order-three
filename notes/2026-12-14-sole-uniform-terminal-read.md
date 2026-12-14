# Why equality preserves the first path

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 1](2026-12-14-sole-uniform-terminal-trace.md) · ordinary proof, part 2

Use the paths of part 1, for one
fixed high assignment a at a time.
At matching positions take matching
children until the first difference,
stripping equal prefixes except at
an observed endpoint. A free name
or a high child on a right turn
cannot match an intermediate
position by the exposed root or
the count. We exclude two other
possible differences.

## 1. Ground

Call the start of an active high
operator product a run. This is
H_t(v) with t≥g in [the walk
proof](2026-12-14-sole-uniform-second-walk.md#1-the-run).
Its first t−1 blocks all display
n_l at offset d−2 in block l,
starting with block zero. They
display no zero from position d−1
onwards. Two such runs cannot
agree with a positive shift through
m₀+1, since the later zero would
contradict that interval. Take
d(g−1)>m₀+2d.

A fixed low term at a right turn's
left child cannot follow any suffix
of the specified path to its high
endpoint. For the terminal stack
or free name this is immediate for
large g. Here is an explicit way
to cover the active run as well.

From the finite collection of
possible fixed low left children,
compute all positions within m₀+1
choices in the full system, stripping
prefixes as needed and retaining
any final stack or free-root test.
Every actual path up to these
lengths is included. Indeed an
inactive name simply stops. Take C
at least h+2 and greater than all
the ordinary stack indices, including
indices in K,U,C names, in this
finite computation. Thus no high
stack or high free name is reached
if g>C+2. In this paragraph C
as a number denotes only this bound.

To exclude agreement of any of the
fixed positions with a run use
the [freshness test](2026-12-14-sole-uniform-second-walk.md#2-before-a-run)
with k=2C+5. The same proof applies
on raising k. At K(1,j) with
j≤C the new slot stacks have
indices at most C+h. A possible
next K with first index one there
is at j=1 and has second index
through h+1. The low calculation
at K(1,0) is unchanged. In
particular before any encounter
with a U or K(i,j) at i>1 the
fixed terms cannot display n_k.

For clarity an encounter right
at the start is possible. In the
first d choices a fixed position
has only fixed observations, and
after **one** left choice its
descendant, when present, is still
among the fixed positions if we
allow the one extra choice above.
Use the test on that descendant
against the proposed run shifted
by one. The compulsory n_k is
still ahead. Any encounter now
would give a later zero in the
zero-free interval of the original
run. Take g>k+10. This proves
the required exclusion for starts
reached within m₀ choices.

Consequently L cannot face R,
since the R side would give a
fixed low left child where the
L side can reach a high endpoint.
A run endpoint also cannot face
a proper position. Follow the
latter's remaining initial L's.
If a right turn intervenes then
one further L gives a fixed low
term. The same freshness argument
after the positive shift applies
with k increased above m₀+2C+5
and g>k+10. Otherwise we reach
a free name, or another run at
a positive bounded shift, both
impossible. The high child case
would require a right turn.

## 2. Unary

Use [the high observation estimate](2026-12-14-sole-uniform-second-origin.md).
Every specified position still
reaches a prefix or free unary
on u of count at least g−2 in
at most h+3 right choices. This
includes an active high operator,
using its projection in §2 of
that proof. Put r=h+4 and require

    g−2 > 4B(2r+3),      d(g−2)>m₀+2.

Neither u nor a fixed low left
child on a right turn can do this.
For u this is the strict decrease
of §1. For a low child its counts
are through 4B, including all
literal names and prefixes. This
follows by evaluation on the low
stack alone, using the product
bounds in §1. A run of L and
an individual R each add at most
4B to the bound, by exactly the
same proof with an absolute bound
on all counts. The fixed ground
openings use through 4B even at
large stack indices.

This excludes L against R. An
active high operator endpoint
cannot face L either, because its
left child is u. Suppose it faces
a right turn. Take R on both sides.
On the high operator side, for
operator level t≥g, the resulting
delay displays σ^{t−2}u after

    d(t−2)+d−2 left choices and one right choice.

On the other side an immediate
high child has the wrong sort or
count. Otherwise follow its path
from there through all consecutive
L. Within m₀ choices it reaches
another right turn or an endpoint.
At a free endpoint it stops. At
an active high product one more
L gives u. At a right turn one
more L gives a fixed low term.
Neither can supply the later high
observation, by the same two bounds.
Thus a right turn is impossible
here as well.

This proves path agreement in
both passes. By the two statistics
in part 1 it proves the claim
about the W_j.
