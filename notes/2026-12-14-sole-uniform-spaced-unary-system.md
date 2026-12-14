# Ordinary and special prefixes with a final y

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [ground bound](2026-12-14-sole-uniform-spaced-ground.md) · ordinary proof, part 5

Keep the finite ground restriction
and stack bound b of part 4. Use
the names and level convention for
Z in [part 1](2026-12-14-sole-uniform-spaced-products.md).
For the unary argument leave the
first product in U **uncompiled**.
It may be J, S or Q on a positive
stack, and its single left choice
always reaches the parameter.
The same Q and S rules are active
throughout. The edit can be restored
for the final finite comparison.

## 1. Two systems

In the ordinary system use ceiling
H on U_p and Z_p, active through
p≤H. All Q,S are active. Include
a fresh inert rigid constant z.
At a second, separate ceiling ℓ≥0
use the [additional syntax](2026-12-14-sole-uniform-passive.md#1-the-systems)
with the following exact rules.

* h_c, c≥0, is a special value
  treated as a nonstack. A prefix
  on h_c gives h_{c+1}. Its product
  on v gives the rigid R_c(v).
  A designated square gives T_c.
  At positive ordinary stack t
  acting on h_c, strip one prefix.
  This gives W_c at t=1, otherwise
  U₀ on the remaining layers
  D(–,1,t,h_c). At an ordinary
  nonstack operator σ^p u on h_c
  use J(u,D(u,0,p,h_c)).
* W_c → A*(n₀,h_c) exactly for
  c≤ℓ. Its first product is raw,
  meaning an R or T. Its last
  operand is h_c and d−1 left
  choices lead to the first product.
* T_c → R_c(h_c). Write I_c(v)
  for the c layers using first
  arguments h_{c−1} down to h₀
  in that order. For c>0 give
  R_c(v) → R₀(I_c(v)) unless
  v=n₀ and c>ℓ. Except for these
  inert cases each raw has a
  **child** b′=I_c(v), with v=h_c
  at T and I₀ the identity. R₀
  has no rule. No raw exposes J.

These products terminate by the
same inductions as part 1 with
the immediate special left clause.
In particular on the right of an
ordinary prefixed nonstack, a
special second input consumes at
least one ordinary prefix level
before any recursive use on that
same special value. At the first
layer from inside, products on
two ordinary nonstacks use the
ordinary termination argument.
At every assignment the third
product still gives a rigid term.
The [parallel reduction proof](2026-12-14-sole-uniform-passive.md#1-the-systems)
applies without change. At a
raw root the operand sort and
count stay fixed and the rule
uses a context on its rigid part.
Two raws with children agree
precisely when their children do.

Specialize from this extra syntax
over the ordinary system into
**either** system at floor N≥2,
using a rigid r of the target.
Keep the sets of special symbols
distinct. Write Φ_r, or Φ, for

    h_c    ↦ σ^{N+c} r
    W_c    ↦ U_{N+c}(r)
    T_c    ↦ S_{N+c}(r)
    R_c(v) ↦ σ^{N+c} r acting on Φv.

This is literal elsewhere. In a
designated square use the stated
T clause. Products in A* and
all nonraw openings commute
literally, using the uncompiled
U path. The first product at W
is now the actual high action
on V₁*(n₀,σ^{N+c}r), including
the square if V₁=y. The operand
is never n₀. At R or T an
available J exposure is

    J(r,D(r,0,N,Φb′)).

In particular specialization
preserves equality at H whenever
N+ℓ≤H, since a W opening and an
R decrease at zero require the
respective ordinary rule to be
active. For R₀ no equation is
required. The same reasoning
works after decreasing N.

## 2. Two kinds of bounds

An ordinary level is a prefix
count, an S index or a U,Z index.
A Q contributes at most one.
Use a constant g at least

    1000(b+h+d+5)²

and at least 100 times the maximum
ordinary level of any retained
ground right side. Larger g works
as well. We use these bounds.

1. An ordinary unary opening of
   index p on an opaque rigid
   parameter introduces levels
   at most max(g,p+g), with every
   level above g directly on that
   parameter. At Q use p=1.
2. At U,Z the new U,Z labels
   are through max(w,p+w), where
   w=8(h+d+3). At Q or a fixed
   K they are through g. At S
   there are no new U,Z.
3. W and I use only low new
   ordinary U,Z labels through g.
   All new ordinary levels in W
   are through g. In I the maximum
   of g and the ordinary levels
   of the input suffices. Ordinary
   levels above g can only be kept
   or decreased on the same bases.

Here are the checks. On two
nonstacks every nonleaf is rigid.
Only S can occur as a new name
and positive counts are inherited
or decreased on the same stripped
arguments, by induction on the
sum in part 1. With a positive
stack and a nonstack every
nonleaf has count zero or one.
Inserting stack layers can put
a U directly on the incoming
nonstack count, never increasing
it. A positive right stack with
prefixed operator uses the first
layer with the count decreased
by one. All later layers there
use two nonstacks. At zero,
a count above h+2 must come from
the incoming count by at most h
successive additions of zero,
including within the spine of A.
The same estimate in the positive
mixed products handles any
intermediate low stack. This
proves 1 and 2 including prefixes
and designated squares. With the
high input special, these additions
on it produce only further special
symbols. The positive mixed product
uses W if it needs the final U
directly on that high input.
This proves 3. In fact in W
and in a layer of I all fresh
ordinary levels apart from those
inherited on unaltered bases
are bounded by 4(h+d+3) when
there are no large input counts.

Write E_j for the bound j on all
ordinary levels in ordinary terms.
In the special syntax use O_j
for this bound, ignoring special
indices. D_j bounds only the
ordinary levels in **pure** subterms,
those without special symbols.
Here D_j as a set is distinct
from D with four arguments.
At j≥g the exposures of nonpure
nonraw terms in D_j stay in D_j.
This follows from 1 since an
ordinary unary parameter there
is nonpure. W uses 3. Each such
exposure has a nonpure child,
by the U path, the left parameter
or the last slot at W. Raw
children also preserve D_j by
3. At c>0 the list I_c retains
special syntax by slot two with
nonstack second input. For the
innermost layer on a stack the
second product either acts on h
with a positive stack or attaches
h directly or via a delay. Each
possibility retains a special
symbol.

For smallness, T_i restricts **only**
ordinary U,Z indices to i. Take
i>2g+w. Mark those through i
strictly above i−w. In either
system an unmarked small root
has small exposed children, a
small raw child or no exposure.
This uses 2 and 3 and imposes
no bound on the separate ceiling.
