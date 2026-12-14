# Moving the ground marker down under a fixed ceiling

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-ground-pump-route.md) · ordinary proof, first part

Let P x y=x (y x V₂ … V_d), d≥3.
All remaining slots are arbitrary.
Use the notation and products of
[ground replacement](2026-12-14-sole-uniform-ground-prune.md).
Keep the same positive restriction a,s
throughout, with a>2h+2. Write

    ≡  for equality at ceiling H.

Keep E_j,F_j active just through j≤H.
All other allowed equations stay active,
including every unary equation. In
particular K(a,t) with t≥s remains inert
as required by the positive restriction.
Keep the same allowed syntax, even at
inactive symbols. The common-reduct
argument applies, since inactive names
are free constants.

Take a large N>s, w=h+2, δ=w+10 and

    i=N+δ,       H≥i.

Small means in T_i as in ground
replacement §1. Use the same 2w marks.
The bounds on N in this note are effective
and independent of H once H≥i. A decrease
of N also decreases i, keeping H,a,s
fixed. Write Φ for specialization at N
and Φ′ at N−1.

## 1. Two comparisons at fixed ceiling

Call the symbolic syntax C from ground
replacement **plain**. We use other
fixed ordinary bounds B≥2h+2 in place
of 2h+2, keeping the two conditions
on mixed stack indices

    K(l,h_c) requires l≤h,
    R_c(n_l) requires l≤h.

Require allowed syntax on ordinary K.
No new condition on high offsets, U,
S, Z or prefix counts is imposed. In
particular no condition is placed on
the activity of a K after specialization.
Use B<s or, for larger B, keep the same
positive restriction on the ordinary K.
The mixed closure proof is unchanged.
Each specialization of a plain term
is allowed for N−1>s,B.

The following two implications hold for
plain x,y at any fixed B, with N large
enough for B.

    Φx ≡ Φy                   ⇒  Φ′x ≡ Φ′y.               (1)
    Φx has a small ≡ representative
                              ⇒  Φ′x has one in T_{i−1}.  (2)

**Proof of (1).** Repeat [stack
lifting §§3–5](2026-12-14-sole-uniform-lift.md#3-an-intermediate-range-that-cannot-be-crossed)
with the conclusion of equality after
decreasing N. All necessary observations
there use full equality, available here.
Use the larger bound B′=L+h+1 only for
a pure side, i.e. one with no high or
raw syntax. At two pure sides the given
proof is unchanged, including all the
equations used in it.

At actual exposures use induction on
the size of a common reduct for ≡.
A mixed K(l,h_c) open at N stays open
at N−1, including E. At other nonraw
terms the ordinary indices are unchanged.
The usual middle exclusion keeps the
bound on a pure side opposite a nonpure
one. At a surviving ordinary unary name
the same indices agree after lowering
since ordinary and high Q indices are
disjoint. A surviving common K is literal
and is uniquely read back. At a raw root
only a raw root can match. The special
comparisons with R₀ on a stack force
literal identity by §4 of stack lifting.

In all remaining raw cases write

    b=I(0,c,v) if c>0, and b=v otherwise,
    b=σ^p u with u rigid

for R_c(v). The second line holds in
the remaining cases because each layer
in I has rigid result. A surviving K
again gives literal identity. Otherwise
the two p agree and there is a properly
smaller common reduct for the images
of u, exactly as in §4 of stack lifting,
including the U₀ and Q survivals. On
either side a K(N+c,t) whose opening
was needed stays active at its shifted
indices. Its first index is still above
a, and an active F stays under H.
The open delay after shifting is the
N−1 layers on Φ′b. They preserve equality
of the stripped inputs when the prefix
counts agree, by rigid substitution.
No intermediate raw decrement needs an
additional K opening. This proves (1).

**Proof of (2).** Use §3 of ground
replacement, again inducting on an
actual common reduct. At an already
small symbolic presentation lower N.
Smallness is preserved by the literal
offset test, with N large compared to
B. At an opposing mark use (1) against
its plain form. At other nonraw roots
use surviving names or actual exposed
children, as there. At raw terms that
require work we have a nonstack b as
above. An inactive F beyond H could
only survive as that same constant
and hence cannot have a small witness.
The dN choices to Φu, allowing the
skipped U₀ block and final Q survival,
give a smaller reduct against a small
term since none of the proper positions
can meet a mark. Use §2 of ground
replacement with B in place of 2h+2
in the bounded delay tests. Apply
induction. Rebuild with the N−1 layers
on the same prefix count and the new
small representative of Φ′u. These
layers use only small or diagonal new
K. This gives the desired representative
of Φ′x. All these steps use just ≡.
A mark against a **literal small J**
can also keep that property. For E
use (2) on the two children of its
opening. For F start with the given
J and use the same raw descent on
b=I(0,c,n₀), c≥11. On rebuilding
use the literal J of the delay.

## 2. Adding one kind of terminal

A short walk through the opening of
a raw symbol need not stay in plain
syntax. For example, after d choices
the position in the actual layers has
lost precisely the outer layer at n₀.
For **plain** b allow a new rigid
terminal Y(b) interpreted by

    ΦY(b) = D(–,1,N,Φb).

For stack b require b high or of index
through h. The term is rigid and
allowed. It is obtained after d left
steps through the open delay of ΦR₀(b),
an active specialization under H.
The symbolic R₀ itself remains free.
If b is a stack the terminal image
itself is small. For a low b at zero
use the K opening bound N+h+1 and
the small-minimum condition. At low
positive b use the two-positive bound.
At a high b the two positive assignments
N−1 and N+c have large minimum and
other new K are diagonal or small.
For nonstack b the layers are fixed
contexts in its stripped rigid part.

Allow Y anywhere in ordinary J,
ordinary unary and prefix constructions.
Keep the **entire operand** of every R
and the parameter of every Q with high
index plain. The earlier high stacks
and mixed K remain available. Use
the same B and call this syntax extended.
There is no nesting of Y inside Y.
Here nonpure includes any term with Y.

The following facts show that (1) and
(2) still hold for extended syntax.

### Separation at a terminal

On a Y image the complete blocks
1,…,N−2 occur, with the same observations
as on an initial raw run after omitting
block zero. Each positive block l has
just stars and l, ending in l. The
first position in a block with observation
l is a fixed offset independent of l.
Call it f, 0≤f<d. This follows from
the positive stack and rigid input
on these layers. In particular there
is no zero during these blocks.

On a walk in the extended syntax until
a first raw, Y or pure K, observations
are ≤B or ≥N when they are stacks,
by the same literal calculation as
in §3 of stack lifting. Thus against
a Y image we must encounter one of the
three by the end of block B+1.

* A first raw supplies a compulsory
  zero, impossible.
* A first pure K is impossible for
  sufficiently large N by the [fixed
  K test](2026-12-14-sole-uniform-turns.md#fixed-k).
  Omitting block zero causes no difficulty.
  After a bounded delay, two later
  zeros or a bound on all later stack
  observations still suffice.
* A Y reached at any positive bounded
  offset cannot agree either. Compare
  the first observation B+2 at position
  d(B+1)+f. The later Y has not yet
  had that observation.

Consequently a Y can match only a Y,
uniformly also with any other fixed
ordinary bound. In these exclusions
one can take lengths beyond all the
finitely many offsets and witnesses
computed in the tests.

The middle exclusion of stack lifting
also persists, with a possibly higher
effective lower bound on N. To see
this use its choice of A₀ and L at B.
In comparing a K with L≤max≤L+h+1,
one reaches a proposed long run starting
between 0 and dA₀. The required B+1
entry forces a first event in the
extended walk within a fixed distance.
At a pure K or raw event use the same
tests as before. At a Y event exclude
its long zero-free segment by the fixed
K test on the **whole** list of K with
L≤max≤L+h+1, including their derivatives
through that distance. This use is
after fixing L. Increase N for these
finitely many tests. For the final
separation of Y at the resulting B′
use the preceding argument with B′.

### Proof of (1) with Y

Induct as before. When both sides are
plain use §1, increasing N for B′ too
if needed. A Y at the root must oppose
a Y. Equal images give equal images
of the plain R₀(b) and R₀(b′) by
putting back the single layer on n₀.
Use (1) for plain syntax and then d
left choices in the shifted equality.
This gives exactly equality at the
shifted Y images.

An active raw symbol **may** now match
an expression which is not raw. Use
its actual opening

    A*(n₀, ΦY(b))

with b as in §1, also allowing the case
c=0 and b a stack. The fixed context
on the rigid terminal has ordinary
coordinates through B. This symbolic
J exposes literally at both floors.
If the image at the raw root is U₀
and this name survives, its parameter
is exactly ΦY(b). Use the smaller
parameter reduct and restore U₀.
If a K survives, use literal identity.
If the root is inactive it can only
survive. All other cases follow the
original induction on the common reduct,
using the extended middle exclusion.
The new syntax is closed at the needed
nonpure exposures. Ordinary unary
openings just copy Y within a rigid
parameter, and the special Q and R
operands stay plain.

### Proof of (2) with Y

The only new case in the induction
is the terminal itself. At a mark use
extended (1), as elsewhere. For stack
b its shifted image is already small.
For nonstack b follow d(N−1) steps
on the layers starting with 1. Every
position before reaching the stripped
part of Φb is a proper intermediate
position of the full N layers. Thus
the same exclusion applies as in §1,
including for an arbitrary prefix count.
Use the smaller comparison for the
rigid part and rebuild the layers with
1 through N−2. This proves extended
(2).

## 3. The index in a Q presentation

Fix the ordinary bound B. Let x be
plain rigid, not raw, and suppose

    Φx ≡ Q_t(v)

for some arbitrary rigid v. We claim
that t≤D or t≥N−1, for an effective
constant D depending only on the fixed
data. This is a statement about a
presentation up to equality, without
any syntactic Q requirement on x.

Take an opening of x, which must be
available. Its two children have plain
expressions with bound B+h+1, using
the ordinary opening bound also at
pure K. Its left child equals v.
The right one equals A*(v,n_t).
For large t the latter after d−1
left choices is H_t(v). Indeed the
first product is σH_t(v), the second
one has stripped operator H_t(v) as
exposed left child. The remaining
products attach arguments. Starting at
H_t(v) are **t** complete blocks,
since v is rigid. After dt choices
one reaches v.

Apply the bounded delay test of stack
lifting §3 to the plain right child at
the fixed start d−1, with the enlarged
ordinary bound. For all sufficiently
large t and N it forces a raw term
aligned at d−1. Suppose t≤N−2.
This raw run also has complete block
t, so v has observation t at left
offset d−1. But v equals the plain
left child. In its first d choices
all observations are fixed low, high,
or stars. Indeed a raw reached there
uses only block zero for these choices.
A pure K reached there needs only
finitely many fixed derivatives. The
earlier walk has the usual gap. Taking
D to include all these ordinary bounds
as well as the lower threshold on t
proves the claim.

## 4. Restoring an old unary presentation

A unary context f here is Q_t,S_p,
shifted Z or U_p, or any of the
intermediate contexts after fewer than
d left choices at U_p. Its length k is
the positive number of left choices to
its rigid parameter, at most d. All
these choices are through active
exposures. At the final step in U one
can have J, Q₀ or Z depending on p.
Indices of S,U,Z have no bound.

Suppose x is plain rigid with bound B,
not raw, and Φx ≡ f(v). Then

    Φ′x ≡ f′(L^k Φ′x),

where f′=f except that Q_t with t≥N−1
is changed to Q_{t−1}. In particular
the displayed k-step walk exists under
the old ceiling after shifting.

For Q_t use v ≡ L Φx. The left child
has a plain expression as in §3 at
both floors. If t≤D use (1) with the
ordinary bound enlarged to include D.
Otherwise read t as a high index with
floor N−1. Every high offset of x
and the left child then increases by
one. Apply (1) from that floor to N−2.
The ordinary bound remains fixed and
the shifted high index is t−1.

For the other contexts follow k steps
on x. Before reaching any raw term,
each step gives a plain expression for
the same position at both floors. Any
K opened in this walk was active since
the whole path exists modulo ≡, and
remains active. An ordinary bound
B+d(h+1) suffices. A raw term strictly
before the end has fewer than d choices
left, since x was not raw. Use its
exposure in §2. Those choices remain
in the first layer. The endpoint now
has an extended expression, still at
a fixed bound. These calculations give
a single extended expression z for
L^k at the two floors. Apply (1) with
Y to x and f(z). This proves the
assertion. The same path calculation
also works **starting** at a raw
term for at most d choices if active,
ending at Y in the d-step case.

All choices of fixed enlarged bounds
are finite here. One first fixes the
ordinary bound on the original x, then
the bounds for the short walks and Q
test. For (1),(2) on these larger bounds
use their own middle tests. None of the
tests asks for another application of
§§3–4.

The [next step](2026-12-14-sole-uniform-ground-pump.md)
changes the ceiling as well.
