# Following the variable number of choices

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-leading-route.md) · ordinary proof

Take A=y V e f … f with s≥1 final
copies of f, {e,f}={x,y}, and a
nonleaf operator in V. We use the
injectivity proofs for [final y](2026-12-14-sole-uniform-leading-inject.md)
and [final x](2026-12-14-sole-uniform-leading-reverse.md).
Use the same systems, P_j for j<s,
F=P₀, E at a literal J, and notation
0=n₀. We verify the changes to the
[preceding argument](2026-12-14-sole-uniform-prefixed-project.md)
for one earlier slot.

## 1. Class operations

Take X,Y to give the literal operands
at B. At J use F for the last slot.
Use the following choices for the other
slot according to the class at the
comparison ceiling, always H+1 if
using two ceilings. Leave a failed
choice undefined.

* With final y take X=F^q E, with
  q from any B presentation, or q=0
  if none.
* With final x take Y=E, except when
  there is a B presentation with a
  stack as second argument, including
  h_c in G. Then take that very stack.

These are mathematical definitions.
They make no effectiveness assumption.
By injectivity and the count formulas
they are unambiguous, and on opening
a B they recover the inputs literally.
In particular even with a predicate
at H+1 they respect equality at H.
They preserve forward reduction of
the obtained values, since at an
opening the result is literally
unchanged. They preserve all level
bounds, and strictly decrease minimum
height on classes. For final x this
uses [the positive stack descent](2026-12-14-sole-uniform-leading-reverse.md#3-finding-a-positive-stack)
and the fact that 0 has height and
level zero. In a J proof constant
choices give the identical answer
on both sides. All other choices
use smaller proofs by [the same rank
rules](2026-12-14-sole-uniform-repeat.md#3-proof-rank),
with s+1 charged at B. In particular
at a J exposure of a newly active B
the choices agree with the old operands.

## 2. Inspection before list recognition

Use [the fixed comparison](2026-12-14-sole-uniform-layer-reflect.md)
with h the height of A, b≥h, M=b+h,
k=M+2. Take N≥k+h+5 and extend the
list notation D_l(v) there through
l=h+1. As before, X after i choices
of Y at a list gives the input
of index l+i for l+i<N. These choices
are literal on B. This excludes the
lists from T_M by testing at i=k.
In U each such list admits strict
descent to r by X and stripping.

Consider a specialization Φ into
an ordinary or separate system of a
symbolic J in D_b. Suppose it has
a B presentation. The first F gives
a symbolic proper subterm. For the
other argument the following checks
suffice for disjointness and nonreturn.

### Final y

Computing E follows the literal left
children for up to s positions. At a
symbolic B reached after t≥1 such
choices the remaining depth is below
s, so the calculation there gives the
second argument. At R(v) on this chain
at depth 1≤t≤s, in G we obtain D₁(v)
for E. In U take P_t first if t<s,
obtaining D₀(v) without entering r.
For t=s in U we have E=D₀(v).
Otherwise E gives a symbolic proper
subterm when defined.

Each further F gives a symbolic
subterm until it reaches a list image.
There it gives D₁ in G or D₀ in U.
After a list has been obtained each
further F simply advances by one.
There are at most h further choices.
Thus X gives a symbolic proper subterm
or one of the indicated lists, except
that we test P_t first at t<s in U.

### Final x

If the second argument is a nonstack,
E works as in [the repeated case](2026-12-14-sole-uniform-repeat.md#2-lists-and-the-risk-of-reaching-the-parameter).
Encountering R on the left chain
gives 0 in G and requires testing
P_t first in U, giving D₀. The stack
0 itself needs only the constant choice.

For a positive stack follow the finite
descent of §1 to find it. At each J
the required E is rigid B(t,b₊) up
to equality, with b₊ the same positive
stack throughout. In G an R on the
left chain gives 0, impossible. At a
whole list image in G its second
argument is rigid, again impossible
by injectivity. In U an R at exactly
depth s gives D₀ with rigid second
argument, also impossible.

An earlier R in U at depth j<s
gives D₀ at P_j. At the first J
we can use this test as for final y.
Later in the descent it is impossible.
Indeed P_j has to agree with F, here
a positive row head t. But F(t)=0
or t is inert, whereas F(D₀)=r
is rigid. This also excludes a whole
U list image later in the descent by
its F. Thus except for the indicated
initial test the descent finds a
literal symbolic B and the required
positive stack is an ordinary symbolic
stack or a symbolic h_c in G.

### Consequences

For disjointness of a nonpure image
from T_M, induct on symbolic size
as in the fixed comparison. At J
against a B in T_M each indicated
list outcome, including an earlier
P_j, is impossible. Nonpure symbolic
subterms are excluded by induction.
Both arguments therefore have pure
representatives through b, possibly
0. Replacing them at B gives children
through M for comparison with the
literal children of J. All other
cases are unchanged.

In U the same inspection gives
nonreturn of r. At a J with a B
presentation any indicated list
gives a strict descent to r. Otherwise
at least one projection is nonpure
by disjointness, and we continue on
that smaller symbolic expression.
As before a J without such a presentation
allows literal left descent. This
uses no restriction on r.

## 3. Recognition and fixed reflection

Compare D_l(v) to a symbolic image
in D_b. Every tested list layer at
i≤k has rigid second input, including
room for the next test by our choice
of N. By injectivity the opposing J
therefore uses X=E at final y and
Y=E at final x. This holds also when
using the larger comparison ceiling.
The [list test](2026-12-14-sole-uniform-repeat.md#recognizing-d₀-and-d₁)
applies verbatim. In U an early P_t
giving D₀ would have to give the
input at index l+i or the list
starting at l+i+1, both excluded
as there. At step k, l+k exceeds
M and is below N. Nonreturn excludes
an ordinary nonpure prefix on r.
Thus each D_l is excluded from
symbolic images, with just the
exception of D₀ in G matching a
list image. A list image in either
system can match only a list image.

Consequently at the first J of §2
an earlier P_j list for j<s cannot
occur, as it must agree with F, a
symbolic image. This argument applies
also in G at final y. At final x in
G an early 0 presents no difficulty.

We now have [fixed reflection](2026-12-14-sole-uniform-layer-reflect.md#4-reflection-at-the-fixed-ceiling)
with separate ceiling H−N. The
argument on common reducts needs
only the level and sort checks and
the forward projections of §1 to
recover list operands. Use height
for that induction. A constant 0
from a J still decreases height.

## 4. Can a further F pass a list image?

Take final y, a symbolic J with a
B(a,c) presentation at the comparison
ceiling, and q>0. After E we have

    E ≈ D(t,0,q,a),    C(a,c)=σ^q t.

Here ≈ is equality at that ceiling.
Suppose one of the q further choices
is taken **on** a literal list image.
Thus at some 0≤l<q,

    ΦR(v) ≈ B(g,w),      g=σ^l t,    w=D(t,l+1,q,a).     (1)

In G the first argument of the list
image is 0, impossible by X. In U
we have

    w ≈ D₀(v),      a ≈ D_{q−l−1}(v),

by F and then further F choices.
Both are rigid. From each we can
reach r by X and stripping. Compare
the J on the left of (1) with the
opening of B(g,w). This gives

    r ≈ J^{s−1}(J(C(g,w),g),w),     C(g,w)=J(w,V(g,w)).

At s≥2 we can go by F from r to
w and back to r by X, impossible
by strict height decrease. At s=1
we have F(r)≈g, a nonstack. So X
at the displayed J must be E whether
or not r has a B presentation. It
gives V(g,w).

We use a simple rightmost path.
In an ordinary evaluation on rigid
terms, ordinarily prefixed terms
and stacks, the stripped result
of a tree ending in a nonstack
can reach the stripped final input
by F and stripping. At a zero operator
the stripped result is already the
stripped operand. For n_j with j>0
take j choices of F in the stripped
list. At a nonstack operator take F
and then as many further F as there
were operator prefixes. Strip the
operand if needed and continue. This
also works with ambient symbols
inside rigid arguments.

If V ends in y this path from V(g,w)
gives w and then r as before. If it
ends in x, use F(r)≈g and strip to
t. At c=0 we have t=strip V(a,0),
so the same path reaches a. At a
positive c, necessarily c=n_j with
j>0. Indeed c agrees with the symbolic
F value, which in U cannot give an
ambient special stack. Then

    t = D(–,0,j,V(a,c)).

Take j choices of F and use the path
to a. In both cases X and stripping
return to r. Every return strictly
decreases height, excluding (1).

Thus if E gives a symbolic proper
subterm, all q further choices end
at another symbolic subterm. The
last result may itself be ΦR(v).
The exclusion applies only when
another F would be taken on it.

## 5. Proof rank and the cut

At a non-list symbolic term with a
B presentation we have now recovered
both arguments by symbolic expressions
in D_b, possibly the fixed 0, with
only the following exception. A J
chain of **exactly s** applications
over R(v) may give

    final y    D_{1+q}(v) in G,   D_q(v) in U,
    final x    D₀(v) in U when the second input is a nonstack.

All these results are rigid and are
excluded from symbolic images by §3.
At final x a zero choice can instead
give an ordinary symbolic outcome.
Any two equal non-list images with
B presentations therefore agree in
whether they are exceptional, and
if so they have the same starting
index. This uses equality at the
larger ceiling to fix q. The actual
formulas are literal, so give the
old argument classes of any old
B presentations as well.

Here is how to apply [the repeated
proof](2026-12-14-sole-uniform-repeat.md#3-proof-rank).

* At equal classes use §3. At a J
  proof use actual children. The
  list, prefix and pure cases are
  unchanged. At a B proof of rank n
  with non-list symbolic sides, each
  has a B presentation at H. In the
  ordinary outcome apply fixed reflection
  to the identity with its B on
  the recovered symbolic arguments
  at H. The premise pairs have rank
  at most n−s−1, sufficient to rebuild
  B. In the exceptional outcome
  P_j for j<s recover the literal
  s right children, and the remaining
  Y choices from the exceptional
  projection recover the R operand.
  Each pair again has rank at most
  n−s−1. Restore R and s applications.
  This proves the same rank transfer
  to the separate ceiling H+1−N.
* For [the joint induction](2026-12-14-sole-uniform-layer-retain.md)
  L uses this rank transfer. In M
  at a mark the high argument must
  still come from h_{j−N}, since
  the exceptional outcomes are rigid
  and the positive stack of §2 has
  a symbolic source. All ordinary
  levels of the symbolic expressions
  here are bounded by b. The parameter
  comparison uses smaller rank or
  equal classes as before. Against
  unmarked small representatives
  every choice still preserves the
  bound, so in the exceptional case
  recover all s right children and
  the operand of R before rebuilding.
  The ordinary case uses the same
  reflection as in the B proof.
  The literal J needed for success
  uses actual children of the mark
  opening, still within the symbolic
  level bound by the product formulas.
  P again uses smaller proofs on
  both arguments of B or the plateau
  in the one-mark J case.

Take b=w=h+2, δ=w+2. Replace i₀
in [the bound](2026-12-14-sole-uniform-layer-retain.md#7-computing-the-bound)
by

    i₀=max(m,b+2h+9+δ).

Then N=i−δ meets §2 even after one
lowering, and H₀=i₀+4w+1 suffices.
For [the finite translation](2026-12-14-sole-uniform-layer-finite.md)
C is a nonstack, so the product with
e is rigid, possibly named. All
following copies attach by J. At a
nonstack second input C is rigid
with the required left path. Thus
the translation applies even when
there are just three slots. This
proves the [decision](2026-12-14-sole-uniform-leading.md).
