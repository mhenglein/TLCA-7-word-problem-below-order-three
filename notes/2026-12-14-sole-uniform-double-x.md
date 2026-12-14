# Periodic core (x x) w

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [common definitions](2026-12-14-sole-uniform-double-basic.md) · ordinary proof

Here α=x. Use S and E as in the
common proof. The case w=y needs
three further types of name, since

    V(n₀,v)

then has core n₁ · v. The case
w=x always has core ω₀ there.

## 1. Extra equations only at w=y

Use the following prescriptions.

    n₁ · σ^p r = σ Q_p(r)      p≥0
    n₁ · ω_i   = σ G_i
    n₁ · n_j   = σ² K_j       j>0.

Represent Q_p(r) and G_i by
A(P,P^p r) and A(P,ω_i) on words.
Represent K_j by I_j(V(P,n_j))
on words. These choices realize
all three prescriptions. For
the last use n₁ n_j→P (n_j V(P,n_j))
and (3) of the common proof.

Open Q_p to the computed A(n₀,σ^p r),
starting at the core σ Q_p(r).
Each x adds a prefix and each y
uses the ordinary product. The last
y gives J with left child r. No
other Q index occurs. Open G_i
to A(n₀,ω_i) with core σ G_i.
Here each x adds a prefix and y
uses the raw free label L or B
according to the prefix count.
The first y uses B. Any later y
has an operand with positive prefix
or a free root. This is the extra
marked ground rule, with a principal
return containing B and no J.
Its raw labels never trim. Both
rules hold on representatives by
the prescriptions just verified.

For K_j compute V(n₀,n_j) with
core σ² K_j, adding a prefix at
x and using n_j on ordinary values
at y. Use as opening of K_j the
stripped result of n_j on that V.
Expand an outer Q once when needed
to obtain J. The following order
justifies exactly the operations
needed here.

### Ordinary and stack operations before the test

Still at w=y, write D_j=n_j · n_j,
an abbreviation for an ordinary
value at j>0. Start with n₁ on
ordinary arguments by Q, and
D₁=σ² K₁. Once n_j on ordinary
arguments is available, ordinary
operators on n_j are given by
Y_p^r(n_j). Indeed the first layer
at positive p has ordinary first
input b, and core J of its designated
square and n_j. The chain then uses
b and n_j on ordinary values,
including the final y=n_j.

Inductively obtain n_{j+1} on
ordinary v by

    n_j · A(n_j,v),             j≥1.

The core is D_j · v. Remaining
operators are n_j and v on ordinary
arguments. The last n_j supplies
a single prefix and stripping gives
Q or J, by induction. Obtain the
reverse order at j+1 as above.
Now obtain D_{j+1} by the same
display at v=n_{j+1}. The core is
D_j on n_{j+1}, just made available.
The rest needs only n_j and n_{j+1}
on ordinary arguments. No K other
than K₁ is needed in these calculations.
There are no streams, and every
operation at fixed stack and prefix
indices is a context on rigid inputs.

This proves the order of construction
for the K openings, including K₁
itself. All steps realize application
by induction using (3), the known
representatives and the word form
of (1). In particular each K opening
holds on representatives by cancellation
of two common P prefixes. Its only
possible K names are K_j and K₁.
It is unmarked. Any needed Q indices
remain fixed in their own openings.
Each rule introduces only finitely
many S indices which then stay
bounded by the common proof. This
verifies finite closure and all the
[comparison hypotheses](2026-12-14-sole-uniform-double-basic.md#4-effective-comparison-and-marking).
At w=x no Q,G,K are required.

## 2. One internal trim before the general test

Fix phase i and put e=E_{i,i}.
This constant exposes L_{i−1}.
At input σ^k r form C_{i,k}(r)
starting at the core

    J(e,z),       z=ω_i if w=x,   z=σ^k r if w=y.

Use Y_k^r for chain y and L_i for
chain x, subject to **one correction**
below. Write C⁰ for the entirely
raw version. Write U and U⁰ for
T^r_{0,k} of the respective values.
All these terms are marked.

The correction applies only if
w=y, k=0 and the innermost chain
operator is x. At that application
to J(e,r) test for h≥0 with

    r ≈ U⁰_{i,h}(e).

If successful, in place of the
raw L_i(J(e,r)) take

    L_{i+1}(e)       h=0,
    B_{i+1,h}(e)     h>0.

There is no recursive test. Indeed
for both corrected and raw chains
we have λ(U)=k+c(r) with

* c(r)=0 for outer x,
* c(r)=1+λ(r) for outer y,
* c(r)=1 with empty chain.

The correction preserves a free
label at the indicated x. Thus
when r is marked take the single
possible h=λ(r)−c(e) if nonnegative.
An unmarked r cannot pass. At r=e
the correction cannot apply, since
U⁰_{i,h}(e) exposes J at positive h
and J or L_i at zero. Consequently
the corrected and raw U at e agree.

The raw expressions have the claimed
representatives on words. On a
successful correction J(e,r)
therefore represents A(ω_i,σ^h e).
The replacement realizes the required
application by the word identity
(2). Hence corrected C is valid
as a word representative as well.

Apply the [common test](2026-12-14-sole-uniform-double-basic.md#5-how-to-apply-a-stream)
using corrected C. At an innermost
x on the core, a trim is possible
only when the correction is tested.
It is precisely the indicated test,
since corrected U on e agrees
with the raw U. Also W_{i+1}(e)
returns L_{i+1}(e) by exposure.
Thus the replacement gives exactly
the computed result. For instance
at m=1, chain x and w=y choose
r=U⁰_{i,0}(e)=L_i(J(e,e)).
This does trigger the correction.
The raw L_i and the returned L_{i+1}
are inequivalent in the auxiliary
comparison. Ignoring this step
would invalidate the proposed
raw-value argument.

## 3. No other internal trim

A previous free label, corrected
or otherwise, cannot trim. A
remaining case would apply x
to a proper suffix q=Y_k^r(t).
Here t is the core followed by
a strictly shorter suffix of the
chain, with the same correction.
In particular the full chain has
at least one y with an x before
it. A trim would require

    T^r_{0,k}(t) ≈ T^r_{0,h}(C_{i,h}(r))                 (4)

for some h≥0. Write C_h=C_{i,h}(r).

At h=k, project left k times and
compare t to C_k. Peel common
operators from the outside. L_i
allows parameter projection and
Y allows the right projection
and then k left steps. A corrected
label differs from a raw L_i and
cannot occur at matching depths
on the two sides since it occurs
only at the innermost chain operator.
It also cannot match J. Thus the
shorter chain reaches the core
first if the comparison survives.
The core cannot match L. To match
Y we need w=y,k=0 by the right
child, and r≈e by the left. Then
the right comparison would equate
r with a suffix on e. There is
no correction on e and every such
suffix exposes J or L_i, whereas
e exposes L_{i−1}.

At h>k project k times. This gives

    t ≈ T^r_{k,h}(C_h).

A free root is impossible. At
a core, its left child e cannot
match T^r_{k+1,h}(C_h), exposing
J or L_i since h>0. At leading
Y the comparison gives

    r ≈ T^r_{k+1,h}(C_h).

This makes r marked. The positive-h
chain contains y, so the principal
path from C_h reaches r using only
L_i and J with at least one J.
This gives the forbidden marked
return of the common proof.

At k>h project h times to get

    T^r_{h,k}(t) ≈ C_h.

The full chain must begin with y.
Write C_h=Y_h^r(v). Since q follows
a chain x, **both** that x and the
y of q remain in v. The left
comparison gives T^r_{h+1,k}(t)≈r.
By the definition of the outer
layer, substitution in the right
comparison now gives

    V(σ^h r,r) ≈ T^r_{0,h}(v).

If h>0 the first y of the full
chain gives left child r on the
left. Hence r≈T^r_{1,h}(v). The
positive-h suffix v is marked
and still contains y, giving the
same forbidden return. At h=0
the left side V(r,r) has m literal
J with left child r above its
core J(J(r,r),r). Follow the common
initial y operators by right
projections. At the first x of v
its root is L or B whereas the
other side still has a J.

Thus (4) fails in all three cases.
It follows that the computed V is
the corrected C modulo ≈. This
proves (2) on all ordinary operands
by the common test.

## 4. Remaining products

At w=y retain the operations already
given. At w=x the auxiliary system
was ready without them. The following
order makes explicit all uses of
the missing products.

* Use the stream on ordinary operands
  as just proved, and on streams by E.
  For any ordinary first input b
  the core in A(b,ω_i) is J of its
  designated square and the value
  of w. The chain and outer ω_i
  therefore act on ordinary arguments.
  Formula (3) now gives ordinary
  operators on streams.
* For either w take an ordinary
  operator on n₀ by Y. At positive
  count the first layer has ordinary
  first input b and core J of its
  square and the chosen w. Above
  this rigid core, b uses ordinary
  products and n₀ adds a prefix.
  The later layers have ordinary
  inputs. This includes any D_j
  acting on n₀ below.
* At w=x take n₁ · v=σ A(n₀,v)
  on ordinary v and streams. Its
  core is n₁ · n₀=ω₀. Each x shifts
  the phase until the first y, which
  occurs at latest in A itself.
  This y acts on a stream by the
  operation just supplied or E.
  Subsequent operands stay ordinary
  and the last y gives a rigid result.
  At w=y use Q,G on these inputs.
  In either case we now have n₁ on
  ordinary values and streams.
* For ordinary operators on n₁
  use Y as in §1. At w=x its core
  uses w=b and remains rigid. Obtain
  D₁ at w=x by n₁ · n₁=σ A(n₀,n₁)
  with core ω₀. Here the remaining
  operators n₀,n₁ on stream or
  ordinary inputs are available.
  The final n₁ gives an ordinary
  value. At w=y use the designated
  D₁ of §1.
* Given D_j at j≥1, take n_{j+1}
  on ordinary arguments and the
  reverse order as in §1, also
  at w=x. The core now applies
  D_j to n_j for w=x, available
  at the preceding stage. Next
  take n_{j+1} on a stream v by
  n_j · A(n_j,v). Its core applies
  D_j to n_j or v. All subsequent
  applications are to ordinary
  values. Finally obtain D_{j+1}
  as in §1 at v=n_{j+1}. Thus all
  these values are ordinary.
* Compute the general n_{j+1} · n_t
  with j≥1 by the same formula,
  since D_j acts on either stack
  and all later operands are ordinary.
  At n₁ · n_t, t>0 use K_t for w=y,
  and for w=x use σ A(n₀,n_t) with
  core ω₀ and the available n_t
  products. At n₁ · n₀ the m+2
  shifts around the core ω₀ give
  exactly the prescribed ω₀.
* Use ω_{i+1} · n_j=ω_i · A(ω_i,n_j).
  The core is J(E_{i,i},z) for
  z=ω_i or n_j. It is rigid. All
  remaining operators act on
  ordinary operands, including the
  last n_j in A and ω_i outside.
  No further stream-on-stack call
  is made.

All operations respect ≈ and
realize word application by the
construction order and (3). Identity
(1) for ordinary operators follows
by separating the first layer of T,
using the square equations. At
stacks it follows from the defining
formulas and the Q,G,K rules where
used. In particular K_t restores
the two prefixes, precisely those
in σ A(n₀,n_t). On streams (2)
now holds for each sort. This
finishes the two implications
of the [decision](2026-12-14-sole-uniform-double.md)
at α=x.
