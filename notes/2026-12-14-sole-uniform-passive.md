# A separate ceiling for the substituted prefix

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-unary-pump-route.md) · ordinary proof, first part

Consider P x y=x (y x V₂ … V_d), d≥3,
arbitrary remaining slots. Fix a finite
ground restriction with bound b as in
[unary reflection](2026-12-14-sole-uniform-unary-lift.md).
Use its syntax including Z(m,u)=Z_{m−1}(u),
m≥2. Allow a fixed inert rigid constant
z. We may add others, always inert.

In this argument the **ordinary ceiling**
H bounds the active U_j,Z(j,−) by j≤H.
All S and Q are active. No other bound
on the syntax of U,Z,S or prefixes is
imposed. The set T_i of small terms
only bounds U,Z indices by i. A term
is small literally, or has a small
representative up to a specified equality.
A mark has type U or Z and index j with

    i−w < j ≤ i,         w=8(h+d+3),

where h≥1 bounds the heights of the V.

We use a second system with one family
of extra symbols. Its ceiling on these
symbols stays fixed when H changes.
The argument will use a uniform result
on proofs in **both** systems. Only the
system without extra symbols will have
to be decided.

## 1. The systems

Call the ordinary system A. For any
ℓ≥0 let B(ℓ) add precisely the high
nonstack syntax h_c,R_c(v),T_c,W_c
of [unary reflection §1](2026-12-14-sole-uniform-unary-lift.md#1-a-high-nonstack).
The subscript of the square T_c is
unrelated to the set of small terms.
Use that note's finite symbolic products,
including its designated square.
All these extra symbols are ignored
by the test for membership in T_i.
Still inspect their operands.

* The h_c are distinct value constants.
  In this syntax they are neither ordinary
  prefixes on rigid terms nor stacks.
* W_c opens by its ordinary symbolic
  rule if c≤ℓ. Otherwise it is inert.
* T_c goes to R_c(h_c). The R₀ root is
  free. At c>0 use the single rule

      R_c(v) → R₀(I(0,c,v))

  **unless** v=n₀ and c>ℓ, in which
  case the root is inert. Here I is the
  c symbolic layers with operators
  h_{c−1},…,h₀. We use the whole
  decrease at once. Its body is computed
  by products without further root
  reductions. A stack operand can never
  change its index or sort.

Call T_c and the active R plus R₀
the raw roots with an operand. Their
**child** is the value under R₀ after
the indicated root steps, allowing
zero steps. Thus at R_c(v) it is
I(0,c,v), at T_c it is I(0,c,h_c).
The inactive exceptions R_c(n₀)
are treated as constants. No raw root
exposes J. A raw child is used only
when explicitly mentioned. It is
distinct from either ordinary projection.

The equations admit finite common
reducts on equal terms at every ceiling.
Here and throughout, reduction means
compatible opening. For clarity, in
either system take parallel reduction
allowing reductions at corresponding
children and optionally a root opening
with the resulting children. The choice
at a root is unique when available,
and is preserved by reductions of
the parameter. The body of an opening
on a rigid parameter is a fixed context.
At R on a value parameter its stack
index, h symbol, or ordinary prefix
count is invariant, so the same context
property holds on its stripped rigid
part. Thus two parallel steps join by
parallel steps. Use induction on the
original term to join their children,
and on the opened side reduce every
copy of a child to that join. On a
side left unopened use the same root
opening if the other side used it.
This proves the diamond, and ordinary
and parallel steps have the same finite
closure. The argument allows inactive
names and unbounded syntax. At a
surviving common name the parameter
has an actual common subreduct.
At a common J use the two proper child
reducts from the actual exposures as
in the earlier proof, and likewise
at R₀ after taking raw children.
In the raw case an identical surviving
R_c with c>0 also forces equal children
by congruence of I. Consequently
two raw roots with operands agree
exactly when their children agree.

**Smallness.** Take i,H large with
i≤H. A small rigid term other than a
mark exposes with small children, has
a small raw child, or is inert. For
ordinary roots this is the [unmarked
calculation](2026-12-14-sole-uniform-prune.md#1-keeping-a-path-through-a-right-delay).
It holds on all rigid parameters.
For W and the I layers the new ordinary
labels have fixed small indices. At a
high input and a stack use the zero
combs or the positive mixed formulas.
A long prefix made on h is still a
high symbol, and the last U directly
on it is W. The other new ordinary
levels at such a layer are bounded
by the fixed mixed bound g of [unary
reflection §3](2026-12-14-sole-uniform-unary-lift.md#3-a-bound-on-pure-subterms).
At two nonstacks there are no new
ordinary U,Z, even at a very large
ordinary prefix count. T uses just
this case. The value of ℓ is irrelevant.

## 2. Necessary observations with extra symbols

In either system use full ordinary
equality, with **all ordinary** U and
Z active, for necessary observations.
Keep ℓ unchanged. The usual left walk
L uses an exposed J and stops if there
is none. A high observation used below
is always an **ordinary** prefix count
on a rigid argument.

Here is a reduction for the necessary
tests in B(ℓ). Map h_c to n₀, all
raw roots to one inert rigid constant,
and W_c to new ground constants D_c,
inert for c>ℓ. For c≤ℓ give D_c the
mapped opening of W_c. Keep all ordinary
syntax unchanged, mapping children.
Only finitely many additional ground
rules are active. This preserves all
equations into an ordinary system with
these additional constants. Indeed each
ordinary unary template uses only ordinary
syntax on a rigid hole. Each ordinary
ground equation is unchanged. A raw
step has identical images, and at W the
equation holds by definition. The map
need not preserve products on arbitrary
h inputs.

All D_c bodies have ordinary levels
through g, independently of c and ℓ,
by the W calculation of §1. More
precisely first fix a bound g₀ for
the ground and W bodies and for new
ordinary levels from a mixed layer
on a high symbol and a stack. Use
it as an **additive** allowance for
ordinary mixed products. Indeed a U
on a given prefixed argument can
have the full input count. Use g≥100g₀
in the tests. The D_c bodies have
the same stack and Q bounds. Thus the
[observation bounds](2026-12-14-sole-uniform-unary-lift.md#4-observations-along-a-bounded-number-of-turns),
[disjointness and nonreturn](2026-12-14-sole-uniform-unary-return.md)
and [recognition](2026-12-14-sole-uniform-recognize.md)
can use this enlarged ground list. They
use only that a ground opening is a J
of bounded level and the walk through
the list stays within the same bounds,
including the possible inert stops.
More explicitly a left walk from a
ground name restarts at level g₀ at
each new ground name, so all positions
through one ground visit have level
at most 2g₀. A left walk followed by a
high right observation above the test
bound cannot give a return. Before a
ground visit it descends to a proper
subterm as in the high return proof.
After the visit that observation cannot
occur. A periodic left walk carrying
a higher test is excluded in the same
way. No bound on the **number** of
ground names enters the estimates.

Use a new symbolic expression x always
in the syntax of B **over A alone**.
In its specialization Φ_r at floor N
use an arbitrary rigid r of either A
or B(ℓ). Thus

    h_c ↦ σ^{N+c}r,          T_c ↦ S_{N+c}(r),
    W_c ↦ U_{N+c}(r),        R_c(v) ↦ C_{N+c}(r,Φ_r v).

No extra symbols of the ambient system
occur literally in x. They may occur
inside r. The collapse just described
therefore sends Φ_r x exactly to the
ordinary specialization on the image
of r. The statements excluding a
pattern follow from the ordinary ones.
One must **not** infer equality of the
original parameters from equality of
their collapsed images. We will recover
them by actual projections.

We use the earlier bounds in the
following form. Choose g as in
[recognition §1](2026-12-14-sole-uniform-recognize.md#1-constants-and-syntax),
including the high return threshold,
with the indicated ground level
allowances. Use

    a=6g,   B=10g,    k=B+6g,    M=k+3g+5.

Here B without an argument is a number.
O_a bounds **all ordinary levels** by
a in the symbolic syntax. D_B bounds
only those in pure subterms, with pure
meaning absence of h,R,T,W. We also
use the same tests with g replaced by
G=100g. Write

    δ=w+10G+20,   i=N+δ≤H.

Take N above all the stated effective
thresholds at G, with two extra units
for lowering the floor. Thus each
boundary index exceeds N+10G+10.
The choices are independent of ℓ and H.
Larger i are always permitted.

## 3. Reflection at a fixed ordinary ceiling

For x,y in D_B, suppose

    Φ_r x = Φ_r y    at ordinary ceiling H

in either ambient system. Then

    x = y in B(H−N) at ordinary ceiling H.            (1)

We may also use G in place of g in
this assertion and N−1 in place of N,
with the corresponding separate ceiling.
Conversely specialization from B(t)
on **any** rigid parameter at floor n
respects equality at ordinary ceiling
H whenever n≥2 and n+t≤H. Indeed the
ordinary templates are unchanged. At
W and the zero operand of R an opening
requires an active index, which stays
within H. At other raw operands the
ordinary C on a nonzero stack or a
nonstack has its literal J, with the
delay factoring through I. The image
of the right side R₀ of a decrease
with c>0 has a rigid operand. The
square step uses the active S rule.
Ordinary and high products and A*
commute as in unary reflection §1.
Increasing the separate ceiling without
changing H preserves every equality.

To prove (1) repeat the induction of
[unary reflection, part three](2026-12-14-sole-uniform-unary-equal.md)
on an actual common reduct. Here are
the details that matter under restriction.

* Two pure terms use their old proof.
  The part of either ambient system
  generated by pure terms contains no
  additional names. With one nonpure
  term, disjointness excludes a pure
  opponent. The high values h_c match
  only the same h_c by nonreturn and
  the pure level bound. Otherwise
  ordinary counts agree at prefixes.
* At nonraw rigid roots the ordinary
  and W openings specialize literally.
  Use the smaller common reducts in
  D_B. All needed openings remain
  active in B(H−N). At a surviving
  ordinary name the same symbol on
  both sides suffices by parameter
  induction, even when inactive.
  A W against an ordinary U cannot
  retain U. That would require a
  nonpure parameter giving r, or a
  pure U of level at least N. Two W
  with a common surviving name are
  identical.
* At a raw image the other term must
  also be raw. A surviving S or Z
  forces identical terms, also at an
  inactive Z. Otherwise both images
  have J exposure and both symbolic
  roots have raw children at the
  indicated separate ceiling. Write
  the children as b=I(0,c,v), with
  v=h_c at T. The right delays are
  D(r,0,N,Φ_r b). By the last-layer
  analysis of part three, the two b
  are identical stacks, identical high
  values, or ordinary σ^p u, σ^p u′
  with equal counts and a smaller
  common reduct of Φ_r u,Φ_r u′.
  The exclusions in that analysis
  follow by §2. The last assertion
  about the actual smaller reduct uses
  literal J through the dN left choices
  in the nonstack case, unchanged by
  any names in r. Use induction on
  the stripped terms and restore the
  counts. Now equality of the raw
  children suffices.

This proves (1). In particular (1)
allows changing r to z and decreasing
the floor, at the same H.

### Recovering a marked parameter

For x rigid in O_{a+g} suppose Φ_r x
agrees, even just at full ordinary
equality, with a mark on s. If the
mark is Z then x is raw. Indeed apply
the [recognition lemma](2026-12-14-sole-uniform-recognize.md#4-recognition)
with allowance G to the collapsed
ordinary comparison. It identifies the
two **collapsed** parameters. The [raw
exclusion](2026-12-14-sole-uniform-unary-return.md#3-recognition-of-a-raw-image)
now forces x to be raw. Thus on the
original terms one left choice gives
r and s. If the mark is U take d−1
left choices first. At every earlier
position a raw term is impossible by
[the short slot test](2026-12-14-sole-uniform-recognize.md#3-two-short-tests).
Thus the choices up to that point have
symbolic expressions. They stay within
the allowance at G, using the ordinary
left-walk bound g and the W first
product. The same Z argument applies.
In particular the paths ending at
r and s have length one or d.

Whenever the comparison holds at H
or H+1 these same paths exist under
that ceiling. Indeed the opposing
mark and all its intermediate steps
are active. An inactive ordinary or
high label on the symbolic side would
be free and could not equal that
exposure. Therefore r and s agree at
the very ceiling used for comparison.
The same proof works starting with
O_{6G} itself, using the allowances
in recognition §§3–4 at G.

## 4. Changing a small presentation at fixed H

For x in O_{6G}, if Φ_r x has a small
representative at H in either ambient
system, then the specialization on z
in **A** has a small representative at
H. We can keep N or lower it by one,
using T_{i−1} when lowering. If the
given representative is literally J,
we can keep that property. We may
start also with floor N−1 and lower
to N−2 while keeping the same cuts
i,i−1, since the slack in δ suffices.
There is **no** bound on r.

Use the actual common reduct induction
of [changing the argument](2026-12-14-sole-uniform-prune.md)
at G, with the following details.

1. At an opposing mark on s use §3 to
   get equality of r and s at H.
   Replace s by r, then apply (1)
   against the symbolic mark and
   specialize on z. This produces
   the same or the preceding mark
   on z. At an unmarked small root
   use the smallness calculation of
   §1 whenever a J is needed. A passive
   raw, inert constant or inactive
   name cannot agree with an exposed J.
2. For pure, high value and square
   cases the new image itself is small.
   For ordinary prefixes use the
   smaller reduct. At J,W and ordinary
   U through 2G use the exposed children
   and the smaller reducts. An ordinary
   surviving U needs only its parameter,
   while survival of W forces its level
   at most i on the small side. Any
   inactive W could only survive, so
   cannot arise against a small term.
   At ordinary S,Q,Z and larger
   ordinary U through 6G use the
   parameter argument of §2 there.
   The short slot and length exclusions
   at such a U use only the full
   observations in §2 above. All
   actual steps used are active.
3. At R_c(v) an inactive Z is again
   impossible. For the raw cases
   needing induction write the right
   delay as D(r,0,N,Φ_r b) with
   b=I(0,c,v). Exactly as in that
   argument b=σ^p u with p≤6G and
   u nonpure rigid in O_{6G}. This
   includes every c>0. The dN literal
   left choices cannot meet a mark
   **before** reaching Φ_r u, by
   [the right-delay exclusion](2026-12-14-sole-uniform-prune.md#1-keeping-a-path-through-a-right-delay)
   applied after the collapse in §2.
   They give the actual smaller
   comparison with a small term in
   the ambient syntax. Apply induction
   and rebuild the ordinary delay with
   the new floor on z. These layers
   use two nonstacks, creating no new
   U or Z. If v=n₀ the Z needed for
   the opening stays active at the
   new floor.
4. To be explicit about requiring J
   at the root, at ordinary J or W
   take the exposed children against
   the given J. At an ordinary unary
   also the small-parameter argument
   gives a small J by opening on the
   new representative, since the
   ordinary index is fixed through
   6G. For a small ordinary U one
   can instead take both children.
   A pure rigid term with this
   comparison has a low J exposure.
   At T use the S opening on z,
   involving only two nonstacks.
   At R with c>0 use the right delay
   even when the original image itself
   was small. At c=0 with stack operand
   the ordinary opening adds indices
   through N+G. With high operand or
   pure nonstack operand use the
   two-nonstack calculation. The
   remaining c=0 cases are covered
   by step 3. These arguments require
   J only when the opponent was a
   literal J, so step 1 at a marked
   opponent need never supply one.

Every invocation of (1) in this proof
uses a fixed ceiling. In the [next
part](2026-12-14-sole-uniform-unary-rank.md)
the proof at H+1 must itself be moved
without increasing its rank.
