# Turning right past an arbitrary operator

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-turns-route.md) · ordinary proof for review

Take

    P x y = x (y x V₂ … V_d),    d≥3,

with arbitrary application trees V on x,y.
Keep the table of [the two-square proof](2026-12-14-sole-uniform-both.md#3-numerical-test-for-both-columns).
At its simultaneous tie

    R>0,   A₀=C+G−R>0,   j=i+R−C

we give a uniform βη decision for all pairs
of words under the finite test of §2.
This includes two divergent inputs.
There is no condition on the kinds of
operators along a path to a maximum.
The test is sufficient only. It can be
used alongside the [suffix test](2026-12-14-sole-uniform-suffix.md).

An example of the conclusion is the following.
Suppose R>C>0 and a V_f containing a maximum
(y^{R+1} x) y has no occurrence of
(y^{R−C+1} x) y. Then the test passes.
Any E maximum works. Positions, surrounding
applications, and other V are unrestricted.

## 1. Left paths in a single V

In each row evaluate a subtree using the
numerical test.

| Row | Zero letter a | High letter b | Base number m |
|---|---|---|---|
| E | x | y | j |
| F | y | x | i−1 |

The numerical values are low t from a^t a
and high N=m+t from a^t b. Both powers are
right combs, t≥0. Every other result is
a star. The ground assignments are n₀,n_m
on a,b. The unary ones are n₀,σ^m r on a,b.
We always strip a nonstack before following
its left walk. As before write L and Rt
for the two choices at an exposed J. We
disregard stripping in lengths.

Calculate a pair consisting of a **distance**
and a **type** for each star subtree. Allow
also an empty answer ∞. A type is either

    H(N,v)     with v a star subtree,
    K(N,T)     with T numerical, low or high.

The letters in the types are descriptive.
In particular the unary calculation uses
the same types, even though it need not
contain any corresponding literal K.

| Operator | Operand | Answer |
|---|---|---|
| 0 | star v | answer of v |
| low t>0 | low | ∞ |
| low t>0 | high N | (dt−1, K(N,t−1)) |
| low t>0 | star v | add dt to the answer of v |
| high N | numerical T | (0, K(N,T)) |
| high N | star v | (0, H(N,v)) |
| star w | any | add 1 to the answer of w |

Adding to ∞ gives ∞. There are no other
cases with star result. Write μ(v) for
the distance, also using ∞ for an empty
answer. A finite answer describes the first
**start** on the left walk. The ground
interpretation is a long run, the unary
interpretation a point with left child r
and a large late count on the right.
Below we justify both interpretations.

Use the baseline and the generous bound B
of [the spacing proof](2026-12-14-sole-uniform-spacing.md#size-convention-and-alignment).
Take i so large that i,j and every high N
exceed 20B. In the unary application also
impose the earlier requirements on P and
parameter identification. Every finite μ
is at most h(1+dh). All the tests below are
on constants or comparisons with a common
linear part, and require no choice of i.

## 2. The test

Choose one occurrence in each row.

* At E use (x^C y) x in a V_e, taking
  the initial y x instead at C=0.
* At F use (y^{R+1} x) y in a V_f.

Process the proper ancestors in the selected
V from outside to inside. These are actual
syntax choices. The chosen branch has
star value at each step.

### E test

At C=0 pass. Otherwise check every occurrence
on this path where the chosen branch v
is the operand of a high numerical N.
Reject the choice if

    μ(v) < ∞    and    dN+μ(v) = di−2.

In particular when j≥i this test always passes.

### F test

Use the following test on a type. Call it
a candidate if either

* it is K(j,0), or
* j=i and it is H(i−1,v) with μ(v)=d−2.

Maintain a length l capped at d−1. Start
it at d−1 for f=2,3 and zero otherwise.

1. Going into an operator, add 1.
2. Going into the operand of 0 do nothing.
   For the operand of a positive low number
   set l to d−1.
3. For the operand v of a high N, reject if
   l=d−1 and H(N,v) is a candidate. In all
   cases set l to d−1 after this step.
4. For the operand of a star w, read the
   answer of **w** from §1. If it is
   (g,type) with a candidate type, reject if

       1+g ≤ d−1 ≤ l+1+g.

   Reset l to zero if w is unprefixed in
   both assignments, and to d−1 otherwise.

At the end reject if C=0 and l=d−1.
The letter passes if some E choice and
some F choice both pass.

The prefix test in 4 is finite. In both
assignments the star results have prefix
counts through h+2. The only operations
in these subtrees adding a prefix are
zero on the left and positive left
stacks on a stack or a nonstack. The
latter add a single prefix to a rigid
result here. A high numerical operator
is a positive stack on the ground and
a prefixed nonstack in the unary test.
Every nonstack operator gives a rigid
result, including designated squares.
Thus one can record both counts at
each star as part of the table.

The length l bounds the number of consecutive
left choices available **before** the present
position, capped at d−1. We count only from
entry into the selected V, including the
extra layers at f=2,3 as explained below.
A reset follows a right choice, after
which there are dp left choices when the
operator has p prefixes. Taking the larger
count over the two applications is safe.

### Why these are the only paths to test

Use the simultaneous criterion and both
stages of [the direct proof](2026-12-14-sole-uniform-direct.md#1-simultaneous-assignment).
As in [the parameter lemma](2026-12-14-sole-uniform-inherit.md#3-along-a-selected-path)
a path to either selected occurrence exists
for every choice in this test. Its endpoint
is F_{i+R} on the ground or Z_{i+R−1}(r)
in the unary application. In the latter
case it has at most h+4 right turns and
meets the hypotheses for parameter recovery,
including on its proper rigid suffixes.
There is no earlier later label on the path.

Use the entrances of the spacing proof
and its exclusions through those entrances,
which do not use the spacing inequalities.
At f=2 start the subsequent walk with the
extra large operator at i, at which the
other source is already excluded. Its
additional di left choices saturate l.
At f=3 there are d extra left choices in
the ground comparison only. We take the
larger count. For e=2 the d extra ground
choices will require the same observation
as at f=3.

Within a V, going into an operator takes
one left step. Going into the operand
of a low t takes dt left choices. At a
high N use dN left choices on the ground,
and Rt followed by dN left choices in
the unary calculation. At a star operator
σ^p w on the chosen operand take Rt
followed by dp left choices. These are
the product formulas. The only new paths
compared with the spacing proof are the
last ones. A turn here can leave a left
path towards an **unselected** start.
This is the reason for step 4.

At E we must exclude a match to F_i or
Z_{i−1}(r) at a proper position. At F a
match to E_j or U_j(r) entails, after
d−1 left choices, a match to F_j or
Z_{j−1}(r). Use the common parameter in
the unary comparison by recovery. A
return to the same source with an equal
parameter is harmless by the simultaneous
criterion.

## 3. Starts on the ground

At a finite answer in §1, H(N,v) represents
the beginning of the walk of dN left
choices in H_N on the value of v.
There are N layers of d choices each.
K(N,T) represents the literal K(N,T).
The row at low t>0 and high N follows
from K(t,N) reaching K(N,t−1) in dt−1
left steps. At a star operator the exposed
left child is its stripped value in every
product. In the empty case we reach a
fixed small K by the same bounded calculation.
Inside any of the extra portions of dp
left choices at a turn the continuation
leads to the chosen operand. There is
no intervening K. This holds also at
e=2,f=3 on the ground, with p=1.

Consequently from an ordinary position,
meaning a rigid position other than a
start or inside a long run, the left walk
in question has a bounded part leading
to its first start or to a fixed K. The
bound holds also if the walk is continued
past a selected right turn by going left
there. A bounded part within a V has at
most h(1+dh) steps, plus at most d(h+2)
remaining steps in one additional product
at a right turn or entry.

### Fixed K

Only low-low records are needed as fixed
ends of the table. A fixed K reached
within a bounded number of steps is
incompatible with an arbitrarily long
initial run going through that point
near its beginning. Here is an effective
bound for this use. Include as seeds each fixed K and its
first 4B left derivatives, which allows
the fixed K to precede a proposed run
start by that much. For each seed
follow its left trajectory in the full
system until two visits to constants
with first coordinate at least two,
or repetition of a constant. Execute the
two visits if a cycle contains such a
constant. This terminates. Between them
K(1,s) goes to F_s if s>0, and K(1,0)
has a fixed finite walk to the next
constant. An infinite succession with
first coordinate one must repeat.

Each indicated visit has a zero at offset
d−1, including K(2,0) since the inner
body is rigid at d≥3. If there are two
such visits the second zero contradicts
a long initial run, which has no zero
from offset d until its last block ends.
In the ultimately periodic case the
stack observations are bounded, whereas
the complete penultimate blocks of the
long run have unbounded last entries.
Take i also large enough for every such
comparison, using the finite distances
and maxima just computed, the maximum
bounded initial delay above and 4B
extra steps of slack. We may use full
equality to test any of these observations.

### A match to F_q, where q=i or j

Its two starts at 0 and dq−2 are compulsory.
Use [alignment by zeros](2026-12-14-sole-uniform-spacing.md#size-convention-and-alignment).
A start within 4B of either one must
coincide with it. In a bounded part use
the following start or the fixed K test.
In the interior of a long run far from
either end the compulsory zero fails
immediately. Within 2B of the beginning
use that start. Within 2B of the end
of an H run, use the bounded continuation
to the next start or fixed K. This last
use only needs the estimate from the
fixed K with the allowance of extra steps.
In particular a match at a position of
a selected path within a V requires a
start **there**.

At H(N,v) the second compulsory start
requires

    μ(v) < ∞,      dN+μ(v)=dq−2.

Indeed these proposed distances are within
B of each other when μ is finite. With an
empty answer use the fixed K argument
at the second run. At K(N,0) the two
second starts require N=q.

At K(N,T) with T also high, the next
start is at dN−1 by the positive rule.
This cannot equal dq−2. With T=t>0 low,
we reach K(N−1,t−1) at d(N+t)−2. Hence
q=N+t would be necessary. But from that
point there is yet another start after

    d(q−2)−2

steps. For t=1 this is the second run
of F_{N−1}. For t≥2 take the two positive
swaps to K(N−2,t−2). Its compulsory zero,
or the zero of that second F run, occurs
at d(q−2)−2+d−1, inside the zero-free
part of the second F_q run. This excludes
the match. All alignments here are within
4B because offsets and t are bounded by
the table. No comparison of the entire
infinite observations is needed.

In applying this argument d−1 steps after a
proposed E_j match we can start at an
ordinary position, in an H run or at its
start. A start strictly before those d−1
steps finish would have its long run at
positive distance ≤d−1 from the compulsory
one, a contradiction. A fixed K before
then is impossible by the same fixed test,
using its finitely many additional left
derivatives through d−1 steps. Thus the
first start must be **exactly** d−1
steps away. When j>i this start must
be the literal F_j by higher separation.
Indeed before the first start the projected
terms stay in T_{i+1}. Even at a low
K(t,N) on the last part the first
coordinate t is small. A K(1,N) there
would require at least d−1 further steps
to the first start and cannot itself be
on the chosen path. The matching E_j
opening also stays in T_{i+1} to the
required literal.

## 4. Two observations in the unary system

Assume the ground cut. Use the bound P
from [§3 of the direct proof](2026-12-14-sole-uniform-direct.md#3-two-bounded-observations-after-the-ground-cut)
and take all high numbers and i,j larger
than P+10 in addition to the other bounds.
Use full unary equality with the ground
restriction held fixed for the observations
in §§4–5. Use the ceiling congruence for
parameter identification and applications
of higher separation.

### No high return even after left choices

Put P′=max(P,h+2) and increase the lower
bound to P′+10 in place of P+10. For
any rigid r, a left walk of arbitrary
finite length followed by a right choice
with observed prefix count >P′, and
stripping, cannot return to the class of r.

Indeed on a literal representative of r the
stripped child must be a **proper subterm**.
A K cannot supply this count. At a J in
the syntax use the literal right child.
At Z, Q and S the right child is rigid.
On passing through the spine of U_p(v)
a high right count from an attachment
V_t(n₀,σ^p v) is possible only on a high
numerical result, in which case stripping
gives v. The first product after these
attachments is J(v,n₀), Q₀(v) or a Z on
v, with no high right count. Continuing
past any such name on the left takes us
to its own parameter. These cases prove
the assertion. Under the proposed equality
the same choices, with the same high count,
can be repeated on the proper subterm.
Strict decrease rules this out.

Call a right child **short** if it is
a stack, has a positive prefix or goes
left in at most 4B choices to a K or
to r. Say that a right child has a
**witness** if it is rigid and after
more than 4B left choices it has a
right child σ^p r with p>P′. These two
conditions are incompatible even modulo
equality. Use the sorts, the bound from
K and, if r arrives early, the high
return exclusion just proved. It is
immaterial where the witnessing walk
would eventually end.

### Where a witness is required

Write

    Z(q) = Z_{q−1}(r),    c(q) = its exposed right child,
    T(q) = (σ^q r) · V₂(σ^{q−1}r,n₀).

The left walk of c(q) reaches T(q) in
dq−2 choices and r in λ(q)=dq−1 choices.
Both Z(q) and T(q) have left child r
and right children with witnesses.
For Z(q) the count q−2 on r occurs
at d(q−1)−1 of c(q). For T(q) check
all three cases.

1. A zero stack gives Z(q).
2. A positive stack n_t gives a right child
   with q−1 layers A*(σ^k r,−) above the
   rigid A*(σ^{q−1}r,n_t).
3. A nonstack v gives q such layers on v,
   with the layer at q−1 rigid.

In all cases the same observation q−2
on r occurs at d(q−1)−1. Thus no point
strictly before r on the stated left
walk of c(q) can be equal to r. Otherwise
T(q) would be on a periodic left trajectory.
From any class on such a trajectory one
right choice followed by left choices has
count at most P, since the class recurs
after entry into the fixed ground list.

Similarly, before reaching r on the d
left choices from U_j(r) no point can
equal r. Its trajectory would be periodic
and pass through Z(j).

## 5. Reading the same table in unary terms

At a finite answer of §1 a start has left
child r and a right child with a witness.
Before the first start every right child
is short. An empty answer leads to a K
with only short right children before it.
We give the details including the portions
of walks needed inside a large operator.

For a nonstack count left choices from its
stripped value to r or the first K, stopping
at whichever is reached in the formal
calculation with r as a hole. A nonstack
operator adds one to its own count. A stack
n_t on a nonstack adds dt to the operand's
count, including t=0. A product of stacks
giving a nonstack contributes zero. Thus on
a V in either unary row the count is at
most h(1+dh). With two nonstacks, or a
positive stack through h and one nonstack,
the count for any nonstack V is at most
h(1+dh) plus the maximum input count,
including zero. Indeed all stacks used here
have indices through h. With two nonstacks
there are no stacks at all. A designated S
takes one left step to its parameter.

### Bounded portions

At a star operator σ^p w we have p≤h+2.
With nonstack operand v the exposed right
leads in dp left choices to stripped v.
With right stack n_t, t≤h, either the
right child is a stack or its left walk
leads through the bounded layers to w.
For t=0, p>0 this takes dp−1 choices.
For t>0, p>0 it takes d(p+t)−1. Indeed
there are p−1 two-nonstack layers, then
A*(σ^{p−1}w,n_t) with d−1 choices to
H_t(σ^{p−1}w), then dt to w. The case
p=1 uses the actual Q opening. At p=0
the rigid operator appends the stack.
All these right children are short.

For a positive low t on a star operand,
the left walk uses t layers on that
operand. For the last layer on the walk
the second assignment has prefix count
≤h+2. It is rigid in all earlier layers.
For a low t on a **high** N only the last
layer sees that high prefix. Until the
first product of the last layer all right
children are short. At any ordinary first
product use the previous paragraph with
right stack through h. At all other
positions the right child comes from a
V on the layer inputs. The count estimate
above gives shortness also when the second
input is high. At that last first product
on high N the operator is σ^N r, with
operand n_{t−1}. This is the required
start of type K(N,t−1) at dt−1.

Likewise in the extra dp choices after
a right turn at a star operator, first
products have a rigid operator or one
of bounded prefix on the last layer,
since the selected operand has star
value. All right children are short
throughout. These bounds only add
d(h+2), d(2h+2) and a fixed number of
copies of h(1+dh) before reaching K or r,
well within B. This proves the asserted
bounded portions by the table. Its low-low
case uses a ground K.

### The large products

At high N the operator σ^N r has left
child r in the resulting product. If the
operand is zero this is Z(N). With a
positive stack n_t the right child has
N−1 layers followed by A*(σ^{N−1}r,n_t).
With any nonstack v the right child has
N layers on v. A designated S uses the
same product on opening. All these right
children have the witness with p=N−2 as
in §4. This verifies both remaining rows
of the table.

We need also the following information
near the **end** of a long series of layers
A*(σ^k r,−). At a point with ≤2B left
choices to the end of the layers and at
least one choice left, the right child is
short, with one exception. At the very
last first product the second assignment
can be a numerical high M. This product,
(σ^M r) · (σ^{N−1}r), is a start with
left child r and a witness on its right.
Indeed the earlier layers have rigid
second input. At an ordinary first product
we either append σ^k r, or on the very
last layer have only bounded prefix on
a star operand. In this last case a
bounded multiple of d suffices to reach r
from the right child. At all attachment
positions the two inputs are nonstacks.
Their stripped counts are at most 2B
plus the count of the residual after the
layers. For the products at issue that
residual is a V value, r after stripping,
or A*(σ^{N−1}r,n_t) with t≤h. Their
counts are at most h(1+dh)+d(h+1).
Applying the count bound at each attachment
gives the asserted 4B bound on its right.
The same estimates apply at the additional
operator for f=2.

### Matching Z(q) at a start

Suppose a start matches Z(q). Then in
its right child a start is required at
dq−2 choices, opposite T(q). Any earlier
start with left child r is impossible.
One more choice would give r equal to a
strictly positive residual to r on the
c(q) side, excluded in §4. A short right
child at the required point is impossible
by the witness of T(q). Arrival at K
before or at that point fails the bound
on a right choice from a ground trajectory.
Arrival at r also fails §4.

For H(N,v) the N layers take dN choices
to the stripped star v. The bounded end
calculation and the table therefore require

    μ(v)<∞,       dN+μ(v)=dq−2.

Indeed the required point lies within B
of the end of the layers. For K(N,M) with
M high the first new start is at dN−1,
on the final first product, so the test
fails. For K(N,0) comparing Z(N) to Z(q)
requires N=q. Use the shorter of the two
right lengths, since every positive
residual of the longer is excluded by §4.

At K(N,t), t positive low, we have N−1
layers followed by A*(σ^{N−1}r,n_t) as
above. In the latter d−1 steps reach
H_t(σ^{N−1}r), whose last first product
is (σ^{N−1}r) · n_{t−1}. All the right
children in these short intervening
portions are short, by the bounded checks
above. At the core's second product the
operator is σH_t(σ^{N−1}r), with just
one prefix. This also gives a short
right child by the same product bounds.
The next start is thus at

    d(N−1)+d−1+dt−1 = d(N+t)−2.

It follows that q=N+t. But the right child
of this last first product reaches r in
d(q−2)−1 left choices. This holds by the
formula for a positive right stack, or
Z(N−1) if t=1. Comparing with the right
child of T(q) would give a high return
from r using its count q−2 on r at
d(q−1)−1. This contradicts §4.

Thus the same necessary tests on a start
hold in the unary and ground comparisons.

## 6. Reading the chosen paths

In the unary comparison, at an interior
position of the dN choices following a
large Rt, the left child is the next
position on the chosen path. It cannot
equal r by [no-return on that path](2026-12-14-sole-uniform-inherit.md#3-along-a-selected-path),
including the endpoint. Thus a match to
Z(q) is impossible there. This argument
uses the ceiling equality for the required
left match. At any other ordinary point
in a V use the short right child against
the witness of Z(q). For a proposed match
to U_j(r), reaching any start sooner
than d−1 steps would reach r too early,
contrary to §4. Similarly arrival at K
or r by d−1 steps is impossible by the
witness at Z(j) and periodicity. A point
inside a long layer sequence at the end
of those d−1 choices is excluded by the
same no-return test if still on the
chosen path. Leaving the chosen path by
going left at a star turn adds only the
bounded part before the next start.
Thus we again require the first start
at exactly d−1.

For j>i, that start must be the literal
Z(j) by higher separation, also on the
unselected continuation. In fact in
the d−1 steps to it we can encounter
no earlier later root. The steps still
on the path have this property. After
leaving it at a star turn, the left
path can only meet a high U before
a start in the low-on-high calculation.
That U itself takes d−1 more choices to
the start, too many after the turn.
All other large labels on these short
left continuations would themselves be
starts. This also proves the closure in
T_{i+1} used for the comparison.

We can finish both arguments together.

* At E a match at a proper position
  requires a start there. On the chosen
  path only H(N,v) at a high operator
  can supply it, since the selected
  branch retains the maximum until the
  terminal. The required spacing is
  excluded by the E test.
* At F a proposed match needs the first
  start after d−1 left choices. The only
  possibilities are K(j,0) or a suitably
  spaced H(N,v). At j>i the H case is
  already excluded. At j≤i we have
  N≥i−1 and dN+μ(v)=dj−2. Hence j=i,
  N=i−1, μ(v)=d−2. These are exactly
  the candidate types in §2.

In the F case suppose the d−1 choices all
remain on the selected path. The required
start can be a chosen high operator only
if l=d−1, excluded at step 3. It cannot
be the initial extra operator for f=2,
which was already treated at entrance.
A literal start must be the terminal,
requiring C=0 and l=d−1, excluded at
the end. The terminal cannot occur too
soon and then be passed, by the earlier
start exclusions.

Otherwise we must follow L precisely
where the chosen route leaves on Rt.
At a chosen high operator its own start
is already too early. Thus this happens
at a star operator, after say u left
choices with u≤l and u<d−1. Its left
child is the stripped w and the required
start must be at

    g=d−1−u−1

on that left continuation. The low-on-high
case in §1 takes at least d−1 by itself,
so a K(j,0) answer at this distance must
come from an actual high-on-zero record. In all cases where the
start is a candidate, step 4 rejects.

This proves the two exclusions. Apply the
simultaneous descent and deletions, in
ground then unary order, and the
[finite comparison](2026-12-14-sole-uniform-spines.md).
The branch on R>C>0 in the introduction
follows because a K(j,0) answer at g≤d−2
on the unselected continuation requires (y^{R−C+1} x) y in the F slot.
At C>R+1 no K(j,0) can occur in this row
and j<i, so only the E test matters.
These are genuine uniform conclusions.
At C=0 the terminal condition remains
and early slots or long paths are allowed
if there has been an appropriate late turn.

For example use the four records of
[the direct case](2026-12-14-sole-uniform-both.md#6-the-decision-and-the-missing-case)
but take V₂=((y x) ((x y) x)) and
V₃=((x y) ((y² x) y)), followed by
(x x) (x y) and (y y) (y² x).
Both chosen maxima require right
turns at star operators. Here C=R=1
and A₀=G=1. In the second chosen slot
the left record x y has type K(i−1,0)
rather than K(i,0). The terminal is
not a candidate. The test passes.

The example with [a common list](2026-12-14-sole-uniform-suffix.md#6-there-really-can-be-a-common-list)
still fails the E test. Its distinguishing
sibling uses information beyond the starts.
Can one recover that information for
arbitrary matching sequences? The
[general one-letter problem](../research/questions/Q005.md)
remains open.
