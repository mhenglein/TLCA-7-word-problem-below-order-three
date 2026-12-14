# Periodic core (y y) w

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [common definitions](2026-12-14-sole-uniform-double-basic.md) · ordinary proof

Use α=y throughout, including when
every leaf of V is y.

## 1. Products before stream comparison

First define n_j on ordinary v by
σ I_j(v). This works by induction
on j. In a layer A(n_t,v) at t<j
with v=σ^p r, start with

    J(S_p(r),z),      z=n_t for w=x and v for w=y.

The chain uses ordinary operators
and n_t on ordinary operands. The
final v gives a rigid J. In particular
at j>0 the result n_j · v has one
prefix. Equation (3) of the common
proof gives representative validity,
and the nested I calculations give
(1) on these operands.

For j>0 designate the square n_j n_j
by σ^{p_j} K_j with p₁=2 and p_j=1
for j>1. At w=y also designate the
core on second input n_j by a rigid
D_j representing (n_j n_j) n_j.
Use the following recipe at A(a,n_j).

* If w=y, start V at D_j.
* If w=x, start at

      J(K_j, T^{K_j}_{0,p_j}(a)).

  This is immediate for ordinary a.
  For a stack a=n_t the innermost
  layer in T has ordinary first input
  b and stack second input n_t. If
  t>0 its core uses the same prescription
  with index t and **ordinary** b.
  The chain uses n_t and b on ordinary
  operands. The final n_t gives an
  ordinary result. If t=0 the core
  is n₁ · b, already defined. The
  remaining n₀ and b operations
  again keep the result ordinary.
  Thus there is no recursive call
  requiring two stacks in this step.

Continue the chain above this rigid
core with a and n_j, for a ordinary
or a stack. All products act on ordinary
arguments. Finish A by applying n_j,
again giving an ordinary result.

For a general ordinary operator σ^p r
on n_j, j>0, use Y_p^r(n_j) from
the common proof. Its first layer
at p>0 uses the recipe just given
with ordinary a, so this works in
both cases. At p=0 use J as always.

## 2. Ground equations

Give K₁ the word representative
I₁(V(n₀,n₁)), using substitution and
application on actual words, and
K_j at j>1 the representative I_j(n_j).
These choices justify the two
counts p_j independently of any
equations. Indeed n₁ n₁ contracts
to P (n₁ V(n₀,n₁)) and (3) supplies
a further P. At j>1 use just (3).

Open the names by the same formulas
on the computed values, including
the core prescriptions of §1.

    K₁ → I₁(V(n₀,n₁))
    K_j → I_{j−1}(A(n_{j−1},n_j))         j>1
    D_j → J(K_j,T^{K_j}_{0,p_j}(n_j))     w=y only.

All right sides expose J. The first
two have a nonempty I acting on
an ordinary operand. For the last,
the first layer at n_j uses the
name D_j as a literal. The prescribed
representatives give the intended
application in §1 by successive
contractions, since **any** needed
stack square and designated core
already have their representatives.
This verifies the ground equations
on words, including D_j where the
stack square has the indicated
number of prefixes.

In the rules of index j, the other
ground indices used are at most j.
In fact the chain products on ordinary
operands require no K,D. The first
layer with two stacks uses the same
square index or a D, and at w=x
the extra calculation of §1 can
use a lower positive stack index.
Each ground rule introduces finitely
many S. Their ordinary templates
need only equal or smaller indices.
Together with the E rules this gives
the effective finite closure required
in [the common comparison](2026-12-14-sole-uniform-double-basic.md#4-effective-comparison-and-marking).
No K,D rule is marked.

For n_i on n_j with j>0 now use
σ I_i(n_j), evaluating the first
layer as in §1. At the square itself
this agrees modulo ≈ with σ^{p_j} K_j
by the rules. At j=1 this uses
n₁ · V(n₀,n₁)=σ I₁(V(n₀,n₁)).
The designated D_j agrees with
the product on that square by its
own rule. At w=x the Y formula
gives exactly the core of §1 for
ordinary and positive stack a.
The zero stack case was computed
in §1 and will also follow from
the right-zero product in §4.
Thus the designations are valid
modulo ≈. In particular they can
be used without recognizing squares
of arbitrary values.

## 3. Stream test when x occurs in V

For the all-y case use [the right
path argument](2026-12-14-sole-uniform-double-pure.md)
instead of this section.

In C_{i,k}(r) take the core

    J(S_k(r),z),      z=ω_i for w=x and σ^k r for w=y,

and apply each chain x by L_i, each
y by Y_k^r. These raw expressions
are valid representatives by the
word meanings of the labels and
ordinary products. C is marked since
w=x or a chain x occurs. The length
c(r)=λ(C) is

* zero with outer x,
* 1+λ(r) with outer y,
* 1+λ(S_k(r)) for an empty chain.

In the last row λ(S_k(r)) is zero
for unmarked r and 1+λ(r) otherwise,
even at k=0. Thus the [stream test](2026-12-14-sole-uniform-double-basic.md#5-how-to-apply-a-stream)
is defined.

It remains to check that **no**
internal L_i in the chain requires
a trim. A suffix value means the
core with some number of innermost
operators applied, possibly none.
Its principal path reaches r by
J and phase i only, using at least
one J. This follows at the core
by the left child of S_k, and at
a chain y by the left child of Y.
An intervening L_i passes to its
argument.

An L root cannot trim. At a core
the right child must be marked
and rigid for a trim, requiring
w=y,k=0 and marked r. With
o=J(r,r) the test would imply

    r ≈ T^o_{0,h}(C_{i,h}(o))

for some h≥0. Following principal
projections down to o and then to
r gives a marked return with J
and at most phase i. This contradicts
§4 of the common proof. Here and
below, any path between equivalent
marked ends must stay marked.

A remaining proper suffix q has
the form Y_k^r(t) for a shorter
suffix t. A trim requires

    T^r_{0,k}(t) ≈ T^r_{0,h}(C_{i,h}(r)).                (4)

Consider the three orders. Write
C_h for the full C_{i,h}(r).

* At k>h project left h times. Now
  T^r_{h,k}(t)≈C_h. The full chain
  is nonempty and must start at y,
  because the left side exposes J.
  One further left projection gives
  T^r_{h+1,k}(t)≈r. If r is unmarked
  then so is t, by projection. In
  that case q is unmarked as well,
  since ordinary templates introduce
  no marks. If r is marked the path
  through t gives the forbidden
  return.
* At k<h obtain t≈T^r_{k,h}(C_h).
  A leading L is impossible. A leading
  Y gives the forbidden return from
  r through C_h by left projection,
  since C_h is marked. At a core
  the right child must be rigid,
  forcing w=y,k=0. Hence
  J(J(r,r),r)≈T^r_{0,h}(C_h), with
  marked r. For h≥2 two left steps
  give the forbidden return via C_h.
  At h=1 the left comparison is
  J(r,r)≈C₁. The chain must begin
  with y. Taking the right child
  gives r≈T^r_{0,1}(t′) with t′ the
  remaining suffix. This gives the
  same contradiction through t′.
* At k=h project k times, obtaining
  t≈C_k. Peel common chain operators.
  L allows parameter projection,
  Y allows right projection followed
  by k left steps. Different operators
  expose different roots. Thus the
  shorter chain is used up first.
  To match its core the remaining
  nonempty chain must begin with y,
  and the rigid right child forces
  w=y,k=0. Its left comparison is
  J(r,r)≈r. This is impossible if
  r is marked. Otherwise the core
  is unmarked, so the remaining chain
  can contain only y. But the peeled
  word was both a prefix and a suffix
  of the full chain. Therefore the
  length of the remainder is a period
  of the chain, and its last period
  consists of y alone. This makes
  the full chain all y and contradicts
  the occurrence of x in V.

This excludes every internal trim.
Consequently C gives the actual
products modulo ≈, and (2) holds
on ordinary inputs.

## 4. Products with streams and the zero stack

Use either §3 or the all-y test,
so the stream formulas on ordinary
arguments and the E rule are now
available.

1. Compute A(a,ω_i) for ordinary a
   or a stack a. Start at J(E_{i,i},z),
   with z=a or ω_i. All subsequent
   applications are to ordinary values.
   The final ω_i returns a rigid value.
   Hence (3) gives both ordinary
   operators and stacks on streams.
   In particular n₀ shifts the phase.
2. At A(a,n₀) begin at ω₀ for w=y
   and at n₁ · a for w=x. The latter
   is available for every ordinary a,
   positive stack and stream. At a=n₀
   assign n₁ · n₀=ω₀ itself. The
   remaining operators have ordinary
   or stream operands only. This also
   covers a=ω_i.
3. Compute ordinary operators and
   stacks on n₀ by (3), with the
   product n₁ · n₀ as assigned.
   Its required identity follows
   because after the core the m chain
   operators, the final y and the
   outer prefix supply N shifts to
   ω₀. In particular on an ordinary
   operator these are exactly the
   right-zero calculations required
   for w=x in §1.
4. Use ω_{i+1} · n_j=ω_i · A(ω_i,n_j)
   for all j. For j=0 use step 2.
   For j>0 the prescription of §1
   extends to a=ω_i. When w=x its
   core applies the designated square
   to a stream by step 1. When w=y
   use D_j. All remaining arguments
   are ordinary and A gives an ordinary
   value. At j=0 an A value may also
   be a stream. Neither needs a further
   stream-on-stack call.

All products respect ≈ by their fixed
sorts and counts, congruence and
the invariant stream test. For (3)
on a stack operator the outermost
prefix is always σ, even on a stream.
Equation (1) follows by taking the
first layer off either list in (3),
with the square and core agreements
of §2 and the special phase check
in step 3. Stream operators satisfy
(2). Each operation above represents
application by the same expansion
order on words. This proves the two
implications of the [decision](2026-12-14-sole-uniform-double.md)
for α=y.
