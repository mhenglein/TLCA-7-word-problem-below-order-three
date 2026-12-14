# Decoding the lifted comparison

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-marker-route.md) · ordinary proof, second part

This completes the [large stack theorem](2026-12-14-sole-uniform-lift.md).
Use the symbolic presentation of its §1.
A word is still built from P and a fresh
variable H. The rigid R_c(v) represents
a stripped high product. There is no rule
on words for removing a prefix from an
arbitrary result. We decode **admissible**
values, and use a common reduct without
trying to decode every position in it.

## 1. The grammar and its words

Use the following simultaneous inductive
definitions. Work with finite derivations.
An admissible value is

* a stack n_t or h_c,
* σ^p u for a stable rigid term u and p≥0,
* σ^p r for an allowed raw r and p≥1.

An allowed raw term r=R_c(v) requires v
admissible. A stable rigid term is one of

* a K, with either kind of right stack,
* J(u,v) with u stable and v admissible,
* a unary name on stable u,
* Q,Z or S on an allowed raw r, or U_p(r)
  for p>0,
* the following special presentation, with
  r allowed raw and v admissible,

      L(r,v) = J(r,A*(r,v)).

This is an abbreviation, not a new name.
No separate admissibility is required for
A*(r,v). In particular the right child of
the last J need not be decoded as a word.
In case of several derivations we allow
any of them, proving agreement below.

Denote a decoding by brackets. Decode
n_t as P^t P and h_c as P^c H. Ordinary
prefixes are P applications and ordinary
J is application. For allowed raw r=R_c(v)
put

    [σr] = (P^c H) [v],      [L(r,w)] = [σr] [w].

Extra prefixes on σr are ordinary. The
following list uses s for either kind of
stack. Write D_w(l,s) for the word obtained
by putting [s] through the l layers
A(P^k P,−) for k=l−1,…,0 in that order.
Decode as follows.

| Symbol | Word |
|---|---|
| K(l,s) | D_w(l,s) |
| Q with right stack s on u | [σu] [s] |
| Z_p(u) | [σ^{p+1}u] P |
| S_p(u) | [σ^p u] [σ^p u] |
| U_p(u) | A(P,[σ^p u]) |

All entries use only admissible expressions.
For Q on n_t we have kept the simpler
argument notation s=n_t instead of the
original numeric subscript t, and likewise
for K. In the table the words on the
right are definitions, including when
the symbol still has a rule.

### Products

For admissible inputs there is an admissible
presentation of the product with word weakly
convertible to the application of the two
input words. The analogous assertion holds
for A* and application of the letter's
written A to the inputs. We give the
verification since using a raw rigid term
as an ordinary input would invalidate it.

Use the product inductions in [the
two-square proof](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself)
with the high left clause treated directly.

1. A stable operator appends by J.
   Zero adds a prefix. A high stack gives
   σR_c(v), with exactly the required word.
2. An ordinary positive stack n_l applied
   to a stack s gives σK(l,s). Apply the
   rule (P a) b → a A(a,b) l times to
   obtain precisely the word P D_w(l,s).
   For a nonstack input use the same l
   layers. Their first inputs are ordinary
   stacks with index <l, and the earlier
   mixed product inductions apply. The
   last output is a U on the stripped
   input to the zero layer. When this
   input has raw stripped part it must
   have positive prefix since admissible.
   Thus the U is permitted and has exactly
   the representative of the zero layer.
3. For a positively prefixed nonstack
   operator on a stack, the direct Q or
   Z clauses give the required word.
   At a designated square in A* use
   the stated S word. These apply even
   on allowed raw parameters.
4. For a remaining positive prefix σ^p u
   on b, with p>0, insert successive
   layers with first inputs σ^{p−1}u
   down through **σu**. Their result is
   v=D(u,1,p,b), using v=b for p=1.
   These inputs are admissible, even if
   u is raw. The product is J(u,A*(u,v)).
   For stable u use the ordinary last
   layer and J. For raw u use **L(u,v)**
   directly. Its word is [σu] [v], the
   required application after exactly
   p−1 root contractions. No decoding of
   a layer with unprefixed raw first input
   is needed.

In step 4 the layers are available by
the original induction, which computes
them from the highest count down. With
two nonstacks use maximum and then sum
of counts, including at x x. For a
positive ordinary stack on the right
use first its index then the operator
count. A high stack on the right follows
the same count argument since a high
left stack is already direct. Designated
squares have no inductive premise beyond
their arguments. This proves the product
assertions. In particular any layer on
admissible arguments has a stable result,
since it is rigid.

### Openings used for decoding

Every stable name has an opening presented
as an ordinary stable J or as L, with
word weakly equal to its given word.

* For K use the written layers, and for
  U the zero layer. These are on admissible
  inputs. For K(l,s) the last layer
  already gives an ordinary J or L
  unless a final name needs to be
  exposed. If the first product is
  a stack, the second has one prefix
  and the third can give a Q. In that case
  use the single root exposure in the K
  convention. The Q and Z cases below
  give the required J. At U the first
  product is already rigid.
* At Q the opening is J(u,A*(u,s)).
  For stable u this represents the root
  contraction. For raw u this is L(u,s)
  with the given word. At Z_p use the
  product of σ^p u with A*(σ^p u,n₀).
  All inputs are admissible since p>0.
  Its word follows by one contraction and
  its root is an ordinary J or L by the
  positive prefix clause. At S_p use the
  ordinary square of a positively prefixed
  input and the same clause.

For an allowed raw R_c(v) decreased to
R_e(I(e,c,v)), e≤c, the new argument
is admissible by the product result.
The decoded words **with one prefix**
agree by c−e contractions from the first
one and evaluation of those layers. This
assertion applies to that actual value
I(e,c,v) before any parameter reductions.

## 2. Arriving at a raw root

All comparisons in §§2–3 use **symbolic
common reducts**, before applying Φ.
A left walk stops at a raw root. Until
then take the exposed left child and
observe whether the right child is a
stack. Joinability preserves these
steps, the observations and stopping.
Indeed if a common reduct retains a
nonraw name one may open it and use
the same parameter reduct in every
copy. For a common J use the actual
children as in §1 of the lifting proof.
For two raw terms one may instead
decrease both to R₀. Their resulting
arguments are joinable since any shared
R_e(w) can be decreased further, commuting
the reductions in the parameter through
the remaining layers.

**Predecessor property.** If a left walk
from a stable term reaches raw, the right
child at the last step before arrival
is a nonstack.

At an ordinary stable J continue at its
stable left operand. Pure K terms introduce
no raw names. At K(l,h_c) one reaches
R_c(n_{l−1}) after dl−1 choices. On the
innermost layer the first product is
σR_c(n_{l−1}) and one takes the left
child of the second. The right child is
a rigid A* layer, also when going via Q.
At L the first step has the stated
property. Q,Z,S also have nonstack right
child and one takes their parameter.
For U take the d choices to the parameter.
If raw it occurs with positive prefix,
so the first product has a nonstack
right child by Q or Z. Otherwise continue
at the stable parameter. This proves the
claim by the finite presentations. No
assertion that every left walk terminates
at raw is needed.

### Reading the right child of L

Suppose L(r,v) and L(s,w) have a common
reduct, with their indicated presentations
admissible. Then r and s have a common
reduct and A*(r,v), A*(s,w) have one
as well. In the latter pair take d−1
left choices. According to v we reach

| v | Term after the choices |
|---|---|
| n₀ | r |
| n_l, l>0 | H_l(r) |
| h_t | R_t(r) |
| σ^p u | J(u,D(u,0,p,r)) |

The table uses the literal first products
with the rigid r, including the case
v=σ^p u with u raw. The positive stack
case uses the H_l construction on the
nonstack r. The first three cases have
a prefixed first product, and the second
product has exposed left child its stripped
operator. In the final case the first
product is already J. The same table
applies on the other side.

* The positive ordinary stack reaches raw
  in dl additional choices with preceding
  stack n_{l−1}. Thus l is determined and
  the other cases are impossible. In the
  nonstack case, if u is raw then p>0
  and the right child is a rigid layer.
  Otherwise use the predecessor property
  at stable u.
* The last line cannot match a raw root.
  Comparing two last lines recovers the
  parameters u up to joinability. The
  right child reaches raw for the first
  time after exactly dp choices. Indeed
  each layer has a rigid second input
  and at its first product one goes to
  that input. Thus p is determined too.
  Moreover the recovered common reduct
  of the stripped parameters is a proper
  subterm of the initial common reduct.
  All d−1 choices from A* to the final
  J in this case go through literal J's,
  since the first product is rigid.

It remains to distinguish n₀ from h_t
and to recover t. Here both endpoints
in the table are raw. The extra R_t has
the bare r as its parameter. That bare
parameter need not be admissible.

### Two raw endpoints in the table

After decreasing the high-stack endpoint
R_t(r) to R₀ the parameter I(0,t,r)
hits raw for the first time in dt choices,
with stack h_{t−1} just before arrival
when t>0. This is again the rigid input
calculation on the layers. Thus two high
stack cases must have equal t.

For the zero endpoint write r=R_c(b)
with b admissible. Its corresponding
parameter at R₀ is I(0,c,b). If c=0,
a match to the rigid I(0,t,s) on the
other side would require b rigid, hence
stable. Arrival at distance zero is
impossible for a stable term. Arrival
with a stack predecessor is excluded by
the predecessor property.

For c>0 the following holds.

* With b=n₀, the first raw root is at
  dc−2. In the innermost layer the
  first product is h_c. Its application
  to the second slot produces a prefix
  on a raw term. The third product has
  that raw term as exposed left child.
* With b=h_j this distance is dc−1,
  since the first product in that
  layer is σR_j(h_{c−1}).
* With b=n_l for l>0 the distance is
  d(c+l)−2. The first product there is
  σK(l,h_{c−1}) and after going to the
  K we have dl−1 more choices.

None of these three distances is divisible
by d since d≥3. Finally for b=σ^p u the
walk takes dc choices to u with no earlier
raw. If u is stable use the predecessor
property for any later raw arrival. If u
is raw then p>0 and the preceding first
product has nonstack right child by the
positive prefix product on h_{c−1}.
This excludes agreement in every case.
The zero and high stack endpoints are
therefore distinguished.

## 3. From a common reduct to equality of words

**Lemma.** Any two admissible presentations
of joinable values have weakly convertible
words.

Induct on the size of a common reduct
W, counting every constructor **except**
prefixes. Treat the initial prefixes in
the same induction step as the stripped
root. The common reduct forces equal
stack symbols or equal prefix counts.
This resolves stacks. In the nonstack
case a raw stripped root on one side
requires a raw one on the other.

* At raw roots the common prefix count
  is at least one. Use the actual
  stripped reduct R_e(t). If the inputs
  have raw parts R_c(b) and R_f(a), then
  I(e,c,b) and I(e,f,a) reduce to t by
  §1 of the lifting proof. These are
  admissible, and t is a proper smaller
  witness. Induction equates their words.
  Use the same h_e application and the
  agreement of the prefixed raw words
  in §1 above, then restore any further
  prefixes. There is no need to expand
  W to a common reduct at R₀.
* A surviving K fixes both inputs at
  that root. At a surviving unary name
  its two parameters reduce to the same
  proper subterm. If raw, restore one
  prefix to both and the parameter
  reduct. This still gives a smaller
  witness. Otherwise both are stable.
  Apply induction to recover the words
  required in the decoding table, and
  use congruence.
* At a common J expose both actual
  roots if necessary. This preserves
  the decoded words by §1. The children
  reduce to the respective proper subterms
  of W after stripping its outer prefixes.
  An ordinary stable J cannot pair with
  L since their left children are stable
  and raw. For two ordinary J's apply
  induction at both children.
* At two L presentations the same
  induction after restoring one prefix
  gives agreement of the left inputs
  [σr] and [σs]. In the right children
  §2 gives either identical stack operands
  v,w or matching nonstack prefix counts
  with a proper common subreduct at the
  stripped operands. In the latter case
  restore the prefixes and use induction
  for v,w with that smaller witness.
  Thus [L(r,v)] and [L(s,w)] agree by
  application.

In the stable cases restore the common
outer prefixes by congruence. This proves
the lemma for arbitrary derivations of
admissibility, including possible different
presentations of one symbolic term.

## 4. The reduction

Given s,t evaluate them in the symbolic
products with P=n₀ and H=h₀. The results
are admissible with decodings weakly
equal to the original words, by §1.
Take B at least the ordinary indices in
both values and at least 2h+2. All of
these data are computed from finite
syntax. Take N₀ from the lifting lemma
at this B.

For N≥N₀ an equality after substituting
n_N gives a common reduct of the two
specializations. Indeed the evaluations
specialize literally, and the original
full products characterize weak equality
by [the two-square proof](2026-12-14-sole-uniform-both.md#both-directions).
The [lifting lemma](2026-12-14-sole-uniform-lift.md#5-lifting-the-common-reduct)
gives a common reduct in the symbolic
syntax. The decoding lemma gives weak
equality of s and t. Conversely weak
conversion is preserved by substitution.
By [C121](../research/claims/C121.md)
both equivalences give the same result
for unrestricted untyped βη conversion.
This proves the theorem.

For example, for any **fixed** pair
of words on H,P a comparison at the
two columns with j=i−1 that has the
form

    V(n_{i−1},P) ≈ A(P,n_{i−1})

is eventually constant in i. It holds
precisely when V(H,P) and A(P,H) are
equal on the free variable. The threshold
for constancy is effective even when the
truth value is unknown. This gives a
different conclusion from [a bound on
a fixed inspection depth](2026-12-14-sole-uniform-mirror.md).
It requires full equality on the ground
after substitution. Equality at a finite
ceiling implies this equality, with no
claim in the reverse direction at that
ceiling.

Reducing one-variable words to closed
words gives no algorithm for either
without a further argument. In particular
it does not compute the recurring counts
of the [fixed-letter restriction](2026-12-14-sole-uniform-retain.md).
The hypotheses here do not cover substitution
of σ^N r for arbitrary rigid r in place
of a stack. The unrestricted one-letter
question remains **open**.
