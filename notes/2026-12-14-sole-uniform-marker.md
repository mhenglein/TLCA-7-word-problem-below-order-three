# Reading a fresh variable through a long run

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-marker-route.md) · ordinary argument

Consider a fixed letter

    P x y=x A(x,y),      A=y x V₂ … V_d,      d≥3

with arbitrary application trees after x.
Use a new inert variable h₀. Compare a
fixed finite list of words built from
P and h₀. Choose either substitution

    ground      h₀ ↦ n_N,
    unary       h₀ ↦ σ^N r     with arbitrary rigid r.

Use full equality in the ground problem.
In the unary problem use the equations
with a fixed finite ground restriction
as specified below and **all** unary rules
active. We give a finite test on the open
words. A difference in the test proves a
difference after substitution for **all**
large N with an effective bound, uniformly
in r. The lengths of the actual projections
used to prove this may grow with N.

In particular a product with h₀ as operator
is left cancellable on any fixed finite list
of operands after either substitution, for
all sufficiently large N. This also works
when the operand is a small stack or h₀
itself, and with distinct prefix counts.
Reading a whole spine with h₀ at its head
requires a second cancellation in the ground
problem. We prove both. We do not assume
termination of any word.

## 1. The finite test

Use [the products](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself)
with a new inert rigid constant h₀.
Continue exposing a nonstack value down
its left spine until reaching h₀ or the
first K. This terminates by the fixed path
to the parameter at a unary name. Describe
the value by one of the following forms.

    n_t,     σ^p (c z₁ … z_l)     where c=h₀ or K(a,b).

Here p,l≥0. Each z is a value. All products
displayed after c are ordinary attachments
J. Exposure to obtain the form preserves
equality. With no new variable this is just
the earlier presentation. With h₀ it is the
same calculation on an extra rigid input.

At a comparison of two forms perform the
following tests.

* A stack matches just the same stack.
  On nonstacks compare p. If either c is
  h₀ require both to be h₀ and both lists
  to have the same length. Compare any
  corresponding operands in the lists.
* With two K heads, one may expose the
  two rigid roots to J and compare either
  corresponding child. When the list is
  nonempty this just uses its last attachment.
  No test of literal K or of l is made here.

Stop identical pairs or any branch one
does not want to inspect. The assertion
holds for any finite test tree, for example
inspection to a prescribed depth. Exhaustion
of a search bound without a difference
is inconclusive.

**Theorem.** If a comparison after the
chosen substitution holds, then so does
every required subcomparison after the
same substitution, and no difference is
found, provided N exceeds a computable
bound for that finite tree.

To give a meaning after substitution to
every intermediate value, take its word
representative on P,h₀ and substitute in
that word. In particular the representative
of K(a,b) is its fixed stack expansion up to
cancellation of the one prefix, as in the
two-square proof. One may use the written
layers representing its opening. J is
application and σ is application of P.
For precision the interpretation of K(a,b)
is fixed at K(a,b). Either description
agrees when that rule is active. The bare
variable h₀ itself may become a stack
or a prefixed value.

Why use representatives? Simply replacing
an inert rigid symbol by a stack in a J
node would not in general give a value.
The products on representatives give the
required equalities on words by the weak
rule P x y=x A and its substitution property.
In particular all the changes to the above
forms before substitution are valid after
it too. For a direct justification, the
product computations and the equations
of the two-square proof are valid on open
words, using the bare variable as its own
representative. The name equations follow
by their representatives, with the initial
K expansion independent of h₀. No attempted
cancellation of an arbitrary application
is involved. Substitute in those weak
equalities and use the product interpretation
in the other direction.

### The finite K restriction in the unary case

Make the ground restriction large enough
for this fixed finite test. This choice
comes before setting the bound on N. Include
the K used in the test, and any K needed
in the preceding finite changes of
representatives and the fixed word calculations
below. These requirements are computable
before substitution.

Indeed for σ^N r as input the stack indices
newly used to evaluate a fixed word are
bounded independently of N and r. A product
of nonstacks makes no K. At a product
involving a stack n_t use the bound through
t in a positive mixed call and the small
bound at zero. A stack output can arise
only by a zero operator on a stack.
The same estimates apply to every subword
in the finitely many fixed weak calculations.
For the weak equation on their values use
the product identity of the two-square proof.
A K equation needed at the root of that
identity has fixed stack inputs. Interpret h₀ directly at the value σ^N r.
No word representative of the arbitrary r
is evaluated. The rigid argument r is
never opened in these changes.
A finite procedure is to keep upper bounds
on all stack indices for every written word
and both sides of each weak step and include
all K up to those bounds plus the fixed
small allowance of the product lemma.
One may increase the starting bounds of
the ground deletion accordingly. This is
important since the unary proof will use
a bound on observations from the finitely
many remaining ground rules.

## 2. Reading the head

We use [the delayed products](2026-12-14-sole-uniform-window.md#1-products-with-a-delayed-layer).
For arbitrary values z define two rigid terms

    B_N(z) = D(–,0,N,z),
    C_N(z) = J(r,D(r,0,N,z)).

Use the indicated names in place of their
exposed bodies when convenient. In particular
write B_N(n_t)=K(N,t) and C_N(n₀)=Z(N),
where Z(t)=Z_{t−1}(r). We work up to equality.
For N≥2 the products of n_N and σ^N r
on z are respectively σ B_N(z) and C_N(z).
In the ground case write B=B_N(z₁) for
the interpreted first operand z₁.

| Formal head h₀ | Ground after substitution | Unary after substitution |
|---|---|---|
| l=0 | n_{N+p} | σ^{N+p} r |
| l=1 | σ^{p+1} B | σ^p C_N(z₁) |
| l≥2 | σ^p (J(B,A*(B,z₂)) z₃ … z_l) | σ^p (C_N(z₁) z₂ … z_l) |

The z in the table now denote interpreted
operands. At a formal K head simply keep
the prefix p and attach the interpreted
arguments to the same rigid constant.
All these formulas use ordinary products.
A bottom designated square in A* has
the equation of its ordinary product.

A **start** in the ground problem has a
long run of stack observations beginning
there. In particular B_M(v) always has
at least the first M−1 complete blocks
on rigid inputs. In the unary problem
a start used here is C_M(v) on r. Its
left child is r, and going right then
taking d(M−1)−1 left steps gives a
position with right child σ^{M−2}r.
These assertions hold for every v. The
outer M−1 layers have rigid second inputs
because d≥3. In the following M=N plus
or minus a bounded integer.

When l>0 at an h₀ head, stripping and
taking l−1 left steps gives a start with
M=N. This distinguishes it from a fixed
K head and determines l, for large N.
Here and below the bounds on l and all
such formal spine lengths are fixed for
a finite list.

* On the ground, [alignment by zeros](2026-12-14-sole-uniform-spacing.md#size-convention-and-alignment)
  forces two starts at bounded distance
  on matching walks to coincide. Each
  run has a zero at offset d−1 and none
  from d through d(M−1)−1. Apply the
  [fixed K test](2026-12-14-sole-uniform-turns.md#fixed-k)
  to the other possible end, including
  all bounded shifts.
* In unary use the [ground bound P′ and
  high return exclusion](2026-12-14-sole-uniform-turns.md#4-two-observations-in-the-unary-system).
  After reaching K no such late high
  observation is possible. Before the
  required start each right child is
  short. It is a stack, has a positive
  prefix, or leads in boundedly many
  left choices to r or a K. This follows
  from the table applied to each of the
  finitely many attached operands. A
  short child cannot equal the indicated
  right child of a start. After reaching
  r this would let r return to itself by
  left choices followed by a right choice
  with more than P′ prefixes and stripping.

The cases of a formal stack or bare h₀ with
prefixes are distinguished immediately by
size and sort. In particular the apparent
one-prefix shift at l=1 on the ground
does not produce an ambiguity since l
has been recovered first. This proves
the shape tests. The exposed J's give
all the child comparisons at K and all
attachments in the table except recovery
of z₁, and on the ground also z₂.

## 3. The first operand

We show that B_N(z) determines z among
the fixed list after ground interpretation,
and C_N(z) determines z among that list
in unary. At either start with subscript M
read the next start on the following walk.
On the ground go left from the start itself.
In unary take its right child and then go
left. Count only the left choices, starting
at zero. Write K(M,t) in this table
for B_M(n_t) or C_M(n_t) respectively.
For M=N the possible arguments z give
the following next starts.

| Argument z | Distance | Start reached |
|---|---|---|
| n₀ | dN−2 | T(N) |
| n_t, t>0 fixed | d(N+t)−2 | K(N−1,t−1) |
| n_{N+c}, c≥0 fixed, ground only | dN−1 | K(N+c,N−1) |
| σ^{N+c} r, c≥0 fixed, unary only | dN−1 | C_{N+c}(σ^{N−1}r) |
| other nonstack, formal h₀ head of length l>0 | dN+l−1 | B_N or C_N on its first operand |
| other nonstack with fixed K head | dN+l | fixed K instead of a start |

Here T(M) is the start contributed by the
second product of A*(n_{M−1},n₀) on the
ground or A*(σ^{M−1}r,n₀) in unary.
Its operator is n_M or σ^M r and the
operand is the second slot, so it has
the start property of §2.

The first two lines use the zero and
positive formulas of
[the turn proof](2026-12-14-sole-uniform-turns.md#3-starts-on-the-ground).
After M−1 layers, zero gives T(M) in d−2
choices. A positive low t gives K(t,M−1)
on the ground or H_t(σ^{M−1}r) in unary
in d−1 choices. From there dt−1 choices
lead to the stated start. H_t here denotes
the last-layer construction for n_t on a
nonstack, with H₁ using its U name.
At a high ground stack one only needs
the first positive step. In unary at a
high prefix the innermost first product
itself is a start. At the remaining
nonstacks the first product leads in
one choice to stripped z, giving the
last two lines.

**Alignment at these next starts.** On
the ground apply the same two tests
as in §2. In unary use the end calculation
of [§5 of the turn proof](2026-12-14-sole-uniform-turns.md#5-reading-the-same-table-in-unary-terms).
Before the next start, in a bounded
neighborhood of the end in this table,
all right children are short. More explicitly,
an earlier layer there has inputs σ^k r
and a rigid residual leading in boundedly
many left choices to r or K. At its first
product the right child is σ^k r, with
k large. The slot values on these two
nonstacks have bounded left lengths after
stripping since each nonstack operator
adds one. At the last layer a nonstack
operand of bounded prefix has the same
property, using the bounded extra layers
of its first product. The unbounded prefix
is the fourth line of the table. A fixed
stack t adds at most the fixed layer and
slot costs of the positive or zero formula.
At the end for a rigid operand use §2.
Thus a start on the other walk cannot occur
earlier, by its witness. When the first
walk instead reaches K, it cannot supply
a later such witness either. It follows
that the indicated distances to actual
next starts must agree. The same argument
works for any fixed shifts of N in the
first two lines.

The two high stack entries on the ground
must have equal c. After their next starts
the following gaps are d(N+c)−1. The
same conclusion for high unary prefixes
will also follow by the nonstack calculation
below. The second line of the table is
the only stack case that could agree with
one of the last two lines, necessarily
the one with a further start.

### The low positive stack against a nonstack

Such an agreement would give

    K(N−1,t−1) ≈ B_N(w)       or       K(N−1,t−1) ≈ C_N(w),

where w is the interpretation of another
fixed operand. This is impossible.

* At t≥3 compare at offset d(N−1)−1
  on the walks just defined from these
  two starts. On the right the observation
  is n_{N−2} or σ^{N−2}r. On the left
  the walk is at K(t−1,N−2) on the
  ground or H_{t−1}(σ^{N−2}r) in unary.
  Since t−1≥2 the outer layer has zero
  first input and rigid second input.
  Its last slot on the ground can supply
  only a small stack or a nonstack. In
  unary it can supply only a stack or
  bounded prefix count. Both contradict
  the required observation.
* At t=1 the next gap on the left is
  d(N−1)−2. It is earlier than any
  possible next start on the right.
* At t=2 the next gap dN−2 forces the
  zero line on the right. At that aligned
  position one must compare K(N−2,0)
  with T(N). On the ground the next
  compulsory zero of K(N−2,0) is at
  d(N−2)−2+d−1=d(N−1)−3, within the
  zero-free part of the T(N) run. In
  unary the right child of Z(N−2)
  reaches r in d(N−2)−1 left steps.
  On the right child of T(N) at offset
  d(N−1)−1 there is an observation
  σ^{N−2}r. This gives the forbidden
  high return from r.

In applying the table to w one only
needs its head form and the bounded
left lengths of its attached operands.
No recursion on arbitrary new w is needed.
Thus the stack cases are distinguished.

### Two nonstacks

Take dN−1 left choices, after the initial
right choice in unary. For z=σ^p u with
u rigid the result exposes

    J(u,D(u,0,p,a)),

where a=n_{N−1} on the ground and
a=σ^{N−1}r in unary. At p=0 the right
child is a, distinguished from all positive
p by sort or prefix. The left choice
recovers u up to equality. It remains
to distinguish positive counts p,q.

On the ground these are bounded, and
in D(u,0,p,n_{N−1}) a long run starts
at dp−1 left choices. The last layer
has positive stack second input and
its first product is σ H_{N−1}(σ^{p−1}u).
After exposing the second product and
going left the stripped result supplies
that run. Alignment gives p=q.

In unary D(u,0,p,σ^{N−1}r) reaches the
start C_{N−1}(σ^{p−1}u) in dp−1 left
choices and r in dp. This works even
for arbitrarily large p. If p<q, equality
of the two delays would make r periodic
under left choices with period d(q−p).
The last position before returning to r
on the longer walk has a right child
with the high witness of §2. No class
on such a cycle has this property, since
every left walk eventually reaches the
fixed ground list or stops, as in
[the periodicity bound](2026-12-14-sole-uniform-direct.md#3-two-bounded-observations-after-the-ground-cut).
This also excludes q<p. Thus in both
applications the two original operands
must agree.

## 4. The second operand on the ground

The common stripped first product B=B_N(z₁)
is rigid. In comparing A*(B,v) for
different v from the fixed list take
d−1 left choices. The results are

    n₀        ↦ B,
    n_t, t>0  ↦ H_t(B),
    σ^p u     ↦ J(u,D(u,0,p,B)).

In the last case u is rigid, with p bounded.
This follows by the same spine calculation
as in §3. For the zero case the first
product is σB, so the second product
has left child B.

* Two nonstacks agree in u by the left
  choice. Their right children have a
  long run starting at dp and dq because
  the rigid end B is reached there.
  Alignment gives p=q.
* For fixed stack indices t≥0 there is
  a run at dt. For positive t the step
  immediately before it has right child
  n_{t−1}. In the nonstack case the
  walk reaches a fixed K in a bounded
  number of choices or has its first
  run at a **positive** bounded distance.
  The step immediately before that run
  has nonstack right child. Indeed with
  an h₀ head of length ≥2 use the child
  A*(B_N(w₁),w₂) in §2. With length one
  the prefix p before u is positive, and
  D(u,0,p,B) is rigid. This excludes
  all matches between these cases and
  distinguishes the fixed stack indices.
* A high stack n_t, t=N+c, gives H_t(B)
  with a run at zero, excluding a nonstack
  or positive low t. Two high stacks are
  distinguished by their runs at dt.
  To compare with zero itself one would
  need B≈H_t(B). The latter has a second
  run at dt with preceding right child
  n_{t−1}. Apply §3 to B. The first four
  lines of its table have gaps different
  from dt by their residues modulo d.
  In the fifth line the right child just
  before its next start is a nonstack.
  When l>1 this is the attachment from
  §2 again. When l=1 the preceding step
  is the first product of the last layer
  on an input with positive prefix,
  applied to n_{N−1}. Its right child
  is a nonstack by the mixed formula.
  The final fixed K alternative cannot
  match either.

This recovers z₂ and finishes the proof
at a single comparison. Apply the implication
successively on the finite test tree.

## 5. Effectivity and limits

Only finitely many formal spines and their
neighbors are needed for each test. In §3
read one further head at w in the disputed
case and include the attached operand lengths
used in checking shortness. All offsets
relative to the stated multiples of N
are constants. Here are more details on
choosing the large-index thresholds.

* Bound all distances between proposed
  aligned starts in the proof by the
  maximum of the absolute differences
  of their constant offsets. Include
  the possible shifts up to a fixed K.
  Require d times the least run subscript
  minus d to exceed this maximum plus
  2d, also taking all subscripts above
  10. Increase N for the finite fixed K
  tests of §2 using the same shift limit.
* For unary shortness, count the left
  lengths of the finite spines to r or K,
  assigning length zero to a stripped bare
  h₀. For a layer near an end in §3,
  count only the bounded number of layers
  from that end that meet one of the
  possible comparisons. A nonstack
  operator adds one to its own length.
  A positive stack t on a nonstack adds
  dt to the operand length. Zero does
  not change it. A stack pair giving a
  K ends the count. These rules bound
  lengths of right children in the slots
  and at the indicated special products
  even when a prefix count is large.
  For a delay with a bounded number of
  layers just use the rules layer by
  layer. Require every witness offset
  to exceed all these bounds and every
  witness count to exceed P′. Include
  also every fixed formal prefix count and
  the small stack and prefix bounds
  in the observation for t≥3.

All these tests increase a finite threshold
on N. In particular no recurrence count,
length bound on a conversion proof, or
termination of an open word needs to be
decided.

This proves a reflection property for
**finite observations**. It leaves open
whether equality itself after substitution
for arbitrarily large N implies equality
on the fresh variable. A comparison could
require unboundedly many formal steps
exposing new arguments. Even universal
agreement of finite observations would
not by itself give a finite common reduct.
The next issue is how much of this test
is needed in actual tied comparisons.

**Subsequent result.** The [lifting
proof](2026-12-14-sole-uniform-lift.md)
and [decoding](2026-12-14-sole-uniform-decode.md)
now prove full reflection for the ground
substitution n_N. The unary substitution
by σ^N r remains a distinct question.
