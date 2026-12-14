# Delaying the last layer of a stack

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](2026-12-14-sole-uniform-both-route.md) · ordinary argument for review

Consider the letter

    P x y = x A,     A = y x V₂ … V_d,     d≥2.

Allow **arbitrary** application trees V on x,y. The
decision below is uniform given the letter and two
finite P-trees, with no normalization hypothesis,
**except for** the simultaneous positive tie

    R>0,       A₀=C+G−R>0

in the numerical test of §3. The syntax test of the
[nested y proof](2026-12-14-sole-uniform-nested.md)
no longer restricts a V. We use its notation and
prior arguments, giving the changes. Refer all-leaf
lists and V₂ a leaf at d=2 to the [guide](2026-12-14-sole-uniform-guide.md).
In the cases needing this argument put
h=max(height of V₂,…,V_d)≥1 with leaves of height zero.

## 1. A name for a product that may request itself

The values are stacks n_i, rigid terms and nonstack
prefixes as in [the diagonal proof](2026-12-14-sole-uniform-diagonal.md#1-a-syntactic-name-for-self-application).
We specify every convention for the new product.

* A* uses the ordinary product everywhere except at
  each bottom y y on the value σ^p z with z rigid,
  p>0. There use S_p(z) as in the nested y proof.
  Its rule opens to the ordinary product of that
  value with itself. In particular **x x** still
  uses ordinary multiplication.
* A rigid operator r gives J(r,v). A zero operator
  n₀ adds a prefix, with σ n_j=n_{j+1}. Two stacks
  n_i,n_j at i>0 give σK(i,j), except at d=2 and
  (i,j)=(1,0) where the result is σ²D, D=K(1,0).
* With a nonstack a and operator σa on a nonstack b,
  use a · A*(a,b). On a stack n_j at a rigid a
  use Q_j(a). When a=σ^p z with z rigid, p>0,
  use Z_p(z) at j=0, and a · A*(a,n_j) at j>0.
  As before Q_j(r) opens to J(r,A*(r,n_j)).
  Z_p(z) opens to (σ^p z) · A*(σ^p z,n₀).
* For n_j on a nonstack b at j>0, return σ H_j(b).
  Form H_j by applying the layers A*(n_t,−)
  for t=j−1,…,1 in that order. Call the result
  σ^p z with z rigid, including the case of no
  layers. Finish H_j with the **name** U_p(z)
  for the last layer. Its rule for p≥0 is

      U_p(z) → A*(n₀,σ^p z).

  In particular n₁ · σ^p z gives σ U_p(z)
  with no recursive call to the same product.

For ordinary K(i,j) open to A*(n_{i−1},n_j)
followed by the outer layers A*(n_t,−) for
t=i−2,…,0. For D in the exceptional product
open to A*(n₀,V₂(n₀,n₀)), evaluating V₂ by
ordinary products. Expand a unary root in a K
opening once to expose J. These K definitions
use the actual last layer when it is present.

### Well-foundedness and shape

On two nonstacks the induction on maximum then
sum of prefix counts is unchanged. The result
is J with stripped operator on the left. No
new K, Q, Z, U or stack is made. S increases
at most to the maximum input prefix count.
All assertions use the checks for x x and S
in §1 of the diagonal proof.

Prove the two mixed orders by induction on
positive stack index j, left order first.
In the displayed H_j construction all evaluated
layers have t **positive** and <j. With the
two assignments a positive stack and a nonstack,
all nonleaves are nonstacks with at most one
prefix. At two stack leaves use the diagonal.
At two nonstacks use the previous induction,
including S at a designated square. Mixed calls
use the earlier index. The first spine product
at t is rigid and the rest attach arguments.
The final U is itself rigid. Thus the left
order is defined, regardless of its future rule.

For the right order at positive j use induction
on the prefix count. At count at least two,
in A*(a,n_j) the nonstack a has one less prefix.
Mixed products with a on the left use that
decrease, or the direct clauses at a nonleaf
operator of count at most one. On the right
of n_j use the left order just proved. Both
nonleaf bounds follow inductively. The first
spine product is σ H_j(a), the second is rigid,
and the remaining products are rigid. The
last call with a on the left has two nonstacks.
This proves totality. At a stack on the right
the mixed result always has the stripped operator
as exposed left child. At a positive stack on
the left strip the one prefix first, then H_j(b)
leads to stripped b by dj left choices, using
the U opening checked next.
Extra mixed K literals are diagonal through j.
New stack and Q indices are at most j, before
any new names are opened.

With one assignment n₀ and the other a
nonstack the numerical subtrees are exactly
right combs of the zero variable. Thus every
stack in a V and every new K coordinate and
Q index are ≤h by the products just proved.
At U_p(z) the first product is J(z,n₀),
Q₀(z) or Z_{p−1}(z) according as p=0,
p=1 or p>1. Later products append J. This
gives precisely d steps to z as required.
At Z and Q₀ the first product is a prefixed
nonstack. The second product is rigid with
stripped operator exposed on the left.
At Q_j with j>0 use the preceding positive
mixed argument. All Q, Z and S rule roots
are J with the parameter on the left.

With two stack assignments the spine checks
of §1 of the nested y proof still apply.
In particular the inner body result at F_i
for d=2 may be prefixed. The outer layers
at i>1 end rigidly. At D the second assignment
is a positive stack or a nonstack and the
new opening gives J. If V₂ at D gives n_t,
then A*(n₀,n_t) is the ordinary opening of
K(1,t) up to possible unary compilation.
For a nonstack it is the new U rule body
at that argument.

### Both directions

All definitions commute with substitution of
rigid values. Tests are on the sorts, prefix
counts and stack indices, never on equality
of parameters. Put σv=P v on word representatives,
n_j=P^j P. In addition to the old representatives
use the actual word A(P,P^p w) for U_p on a
representative w. Thus at n₁ on a nonstack
the name represents exactly the layer in
the contraction (P P) b → P A(P,b).
For larger j the remaining layers act as
before and the last name still represents
the entire last layer.

The inductions for multiplication above give application
on word representatives. At a designated S use its
representative directly, and similarly for U. This also
verifies both new equations on words. For K use the
stack expansion and cancellation as in §1 of the
diagonal proof, including its separate representative
of D. Conversely, replacing a designated S by ordinary
multiplication or a last U by A* is an equation. The
outer H construction therefore gives exactly the
needed equality (σa) · b ≈ a · A*(a,b), with the
interpretation σ n_i=n_{i+1}. In the exceptional
case n₀ · A*(n₀,n₀) gives σ(n₁ · v), with
v=V₂(n₀,n₀), hence σ²D modulo the D opening
by the two cases for v. This proves the weak
equation in the value congruence. Every operation
respects that congruence by the rigid substitution
property and preservation of the prefix and
stack sorts. The two directions and
[C121](../research/claims/C121.md) give exact
βη comparison of the input translations.

The common-reduct proof still applies. At an
opened unary root corresponding children agree,
even on an equality retaining the unary root.
In particular equal U_p roots imply equality
of the parameters by the d left choices. In
deleting rules for separated U_p, common-reduct
induction can still use the parameters. If both
roots survive, compare the parameter subreducts.
Otherwise their common reduct has J root and
the left path in both rule bodies goes through
the same fixed J nodes and possibly the same
Q₀ or Z on the parameter. At that last name
either it survives or its left child in the
two openings is the parameter. Thus a proper
subterm of the common reduct witnesses equality
of the two parameters in all cases.

## 2. The positive restriction

Use [§§2–3 of the nested y proof](2026-12-14-sole-uniform-nested.md#2-large-unbalanced-pairs)
with its m, h, bounds and absolute smallness test,
including the complete group test of the diagonal proof.
Here are all the changes required.

* Still use b for the maximum K coordinate or Q
  or stack index. A unary opening adds only small
  or diagonal K, and preserves b bounds ≥2h+2.
  Use §1, including U on n₀ and a nonstack.
  The K opening bound B+h+1 at B=max(i−1,j)
  and the separate bound 2h+2 at D follow as
  before. All records of the inner A are
  retained away from D. Any other K added is
  small or diagonal. At i>1,j>0 the stronger
  b bound max(B,h) applies. Both x x and y y
  there give diagonals. The only possible
  off-diagonal records are still K(j,i−1)
  and K(i−1,j) in the **inner** A. The last
  zero layer need not be diagonal. At d=2,
  V₂=(x x) x, opening K(2,1) supplies an
  additional K(1,0) there. These extra
  off-diagonal literals have both indices
  through h, so the same size bound, the
  restriction outside small minima and the
  backward step for large minima still apply.
  At E_j, records may now have
  one positive coordinate ≤h and one high.
  Drop the old assertion excluding these.
  This does not affect the backward step for
  minimum >2h+2 and difference >2h+2.
* In the syntactic trace through U_p(r)
  prepend W₀ with last entry changed to a
  star for p>0. This is its actual path to
  r. At zero x only pure x right combs can
  give numerical entries among the V. At
  positive x and nonstack y all nonleaf
  arguments yield nonstacks. Thus the W_t
  blocks, the positive groups and the two
  runs of F are unchanged.
* In the safety test, impose safety on the
  parameter of U without any additional
  condition. Its extra block uses singletons
  through h and stars. On a formal hole its
  opening is safe by §1. All uses of stacks
  in that body are through h, so the ordinary
  mixed closure applies at these low levels.
  More explicitly, first prove both mixed
  closures on syntax. At a positive left
  stack the last step adds U, contributing
  exactly the first block of the required
  group. Earlier layers use the induction at
  smaller positive levels. At a positive
  right stack the only new mixed requests
  are those of §1. At a zero stack the
  clauses are direct. This proves the mixed
  closures before checking the unary bodies.
  In those bodies all new J tests at stacks
  ≤h are automatic. For the mixed parts in
  Q_j at larger j, the two closures work
  as before. New small literals in either
  zero orientation are terminals.
* Thus any product on opaque rigid holes with
  fixed prefixes contributes a single safe
  piece on arbitrary subterms as before.
  Unary exposures on a hole preserve safety
  up to reaching the hole or a new terminal.
  In particular the extra piece allowed
  before arrival at an original parameter
  still suffices. In a K definition direct
  evaluation of the last layer also gives
  one safe piece on a rigid hole. When the
  last layer is on a prefixed hole the
  changed last entry is allowed.
* The forward path through a selected x y
  at two positive assignments now permits
  either diagonal at the front. Its length
  bound already charges d steps per H layer.
  A U on that route costs d to enter its
  parameter. The backward argument still
  applies since an intervening layer on
  an opaque rigid input must expose a copy
  of it before visiting a large unbalanced
  literal without another K opening.

More precisely take c₀=4h+7 and U,a,s there,
where the number U used in the distance bound
is unrelated to the new name. Require for j>0
and max(i,j)≥s that min(i,j)≤h or min(i,j)≥a.
Stop K(a,J) with J≥s. The new small-coordinate
case at E also preserves this condition.
When x y is absent use again the absolute
bound on |2(i−j)−1| **outside** small minima.
At either column a large positive pair not
of small minimum has difference ≤h+1.
Otherwise use extraction and the cost of
the last ⌊J/4⌋ openings as before. This
justifies these stops on the projections
needed for comparing the two inputs.

## 3. Numerical test for both columns

Let ε denote occurrence of x y. For K(p,q)
with q>0 and min(p,q)≤h use

    w(p,q)=max(p−1,q)             if ε,
           max(p−q,q−p+1)        otherwise.

At p>1 this is nonincreasing on the inner
successors K(q,p−1) and K(p−1,q) when
present. E_w=K(1,w) is reached by the
prescribed swaps and decrements. Other
off-diagonal literals of small size can
increase w. For example take just
V₂=(x x) (x (x x)). The last zero layer
at K(2,1) supplies K(1,2), raising the
weight from 1 to 2. Such literals use the
fixed low bound of §5. Use the record test of the
[nested y proof](2026-12-14-sole-uniform-nested.md#4-numerical-records-with-a-small-coordinate)
on the entire A. Write F_i=K(i,0). A high
number in the two rows has the form

    E_j on (0,j)     high = j+v     from x^v y,
    F_i on (i−1,0)   high = i−1+v   from y^v x.

Other numbers are low, from pure right
combs on the zero variable. A low positive
number t is at most h. The spine y x at
F_i contributes v=1. This description holds
at row index at least 2h+5 and can be read
symbolically with two kinds of numbers. Use
the following table of maxima over numerical
records of A, each taken together with its
displayed default. In each row n denotes
the subscript of the source.

| Source | (high,0), first coordinate minus n | (high,t) or (t,high), w minus n |
|---|---|---|
| E | C, default 0 | A₀, default 0 |
| F | R, default 0 | G, default −h−2 |

Both high gives no entry. The offsets are
constant, by substituting the displayed
values in w. The defaults for R,A₀ bound
actual shifts from above when negative.
C is always attained because y x gives
(j,0) at E_j. All positive maxima are
attained. The default for G has G+C<0,
so every G needed for a positive combined
rise is also attained.

This table gives upper bounds at large
indices on all F indices and all positive
weights at minimum ≤h up to the fixed small
exceptions. Any pair with both high entries
lies in the region of large minima or below
the positive cut. If both entries are low
or the literal is small, only a bounded
index can occur. A diagonal having small
minimum is small. A literal with one high
and one low positive entry has a path to
E_w without leaving the region of small
minima. This uses x y only when ε holds.
If ε fails, then C=A₀=0 since v=0 at E
and the weight is at most j.

## 4. The unary table

Use U_j in the E row and **Z_{i−1}** in
the F row. Count the index of Z_p as p+1
and that of U_p as p. This convention is
only for the bounds. Fix H=8(h+d+3).
Use a fresh rigid hole z.

For j>0 and the nonstack σ^p z, mixed
products add no Z, and the following f
bounds new U indices by max(H,f).

| Product | f when ε | f otherwise |
|---|---|---|
| n_j on left | p | p−j+1 |
| n_j on right | p−1 | p−j |

All new U with index >H are on z, and
U_f(z) occurs whenever f>H.

Indeed for j=1 on the left the product
is σU_p(z). At j>1 only the first layer
A*(n_{j−1},σ^p z) sees a possibly large
prefix count. Later layers see a rigid
input, ending with U₀. In the first layer
new high calls can occur only at a mixed
bottom. All nonleaves are nonstacks with
at most one prefix. Mixed calls on those
counts give indices ≤H, and two nonstacks
supply neither name. The mandatory y x
gives the right row at j−1. When ε holds,
x y gives the left row at j−1. This gives
the claimed maximum on the left. In the
right order p≤1 gives a direct clause.
At p>1 the first product in A*(σ^{p−1}z,n_j)
gives the left row at j with one less
prefix. A bottom x y requests the right
row at a smaller count and cannot improve
it. There is no stack zero in any of these
layers, because the last layer is a name.
Both maxima and retention thus follow by
the same induction as in §1.

In the U_j opening the high numerical
results of §3 correspond to σ^{j+v} z.
For Z_{i−1} they correspond to σ^{i−1+v} z
in A*(σ^{i−1}z,n₀). The outer two-nonstack
product adds neither name. In both calculations
the low numbers are exactly the stack
subexpressions. Every other nonstack prefix
count is at most h+2. Only a zero on the
left adds one to a count, and in the tails
every such chain has length at most h.
A positive left stack gives at most two
prefixes. The first spine product has
already been accounted for and the second
is rigid in both rows.

Consequently all new U or Z of index >H
come from the following record types.

* At (high,0) a high count q yields Z_{q−1}(z)
  with index q, exactly the F number.
* At (high,t) and (t,high), t>0, the mixed
  table yields U of maximum index w.
  Smaller U on z may occur as well. Here for a high
  count q the values in the first orientation
  are q−1 or q−t, and in the second q or
  q−t+1. These agree with §3 whenever high
  and low are separated by the stated threshold.
* Two high counts give two nonstacks and no
  new U or Z. Other products only contribute
  small indices.

Thus at large row indices the table of §3
applies to unary labels, with upper bounds
floored at H. Every required maximum above
H is realized **on z**. In particular none
of these high names is an ancestor of
another such name in the formal opening.
Q_j with positive j has only small new
indices by the mixed proof on a rigid
parameter. Q₀ uses the F calculation on
a rigid parameter and all its new indices
are also small. S makes neither name.
For row subscripts below 2h+5 the same
calculations with counts at most 3h+6
give only indices through H.

## 5. Two applications of the same order

First work on the K symbols inside the positive
restriction. Use f to bound F indices and p
to bound positive weights of minimum ≤h.
Second, after fixing the K rules, use f to
bound Z indices (counted with the shift) and
p to bound U indices. In each application
write E_n and F_n for the two rows, hence
U_n and Z_{n−1} in the second application.
The bounds are exactly the two coordinates

    E_n supplies   f ≤ n+C,    p ≤ n+A₀,
    F_n supplies   f ≤ n+R,    p ≤ n+G

for the new labels, with fixed low exceptions.
An entry used as a positive increase or a
required cross maximum is attained as described
in §§3–4. Positive weights in the K comparison
include E indices since w(1,q)=q.

Take the initial stage so large that all bounds
in it exceed a baseline N. In the first
application let N=max(s,H,m)+10(h+d+5)
with m the input b bound. In the second take
N at least this large and greater than the
indices in both inputs and all retained active
K rule bodies, counting only U and Z here.
For example start the running index in either
application at N+2(C+R+A₀+|G|+10).
The baseline absorbs all fixed exceptions.
Below 2h+5 use the elementary bounds of §§2,4.
In the K application a transition entering
small minima from above h on two positive
assignments has maximum <s, or enters a small
diagonal. A new diagonal of higher minimum
does not use p. All noncolumn transitions
therefore preserve the bounds by §3. In the
unary application all other active rules
preserve them by §4 and choice of N.

### Zero F rise

When R=0 set L=max(A₀,C+G) and use at
running index j

    f=j+C−1,    p=j+L−1.

Every allowed F preserves the bounds, since
f+G≤p. Every E_n at n<j preserves them too.
At L=0 the sets are closed. At L>0 assign
E_j only. Its opening fits the next set.
Reach E_{j+L} directly if A₀=L, otherwise
via F_{j+C} and the G maximum there.
No other assigned root is needed on the way.

### Positive F rise

Use the [two orders](2026-12-14-sole-column-order.md)
with the present R in place of D. At running
index i put

    L=max(A₀,C+G−R),    j=i+R−C,
    f=i+R−1,            p=j+L−1.

At every step increase both thresholds by one,
using the intermediate set with only f increased
when L>0. At F_n for n<i use n+R≤f,
n+G≤p. At E_n for n<j use n+C≤f,
n+A₀≤p. At L=0 this includes all allowed E.
Here are the assignments in order.

| Condition | At (f,p) | At (f+1,p) |
|---|---|---|
| L=0 | F_i to F_{i+R} | no intermediate set |
| A₀>C+G−R and L>0 | F_i to F_{i+R} | E_j to E_{j+L} |
| A₀<C+G−R | E_j to F_{i+R} | F_i to E_{j+L} |

In the second line i+G≤p, so F_i preserves
the intermediate set. In the third j+A₀≤p,
so E_j preserves it. In either case the other
opening fits the next full step. In each cell
the destination is a later assigned symbol
absent from that cell's set. The table makes
no assumption that G≤R. It is important that
R be attained when used for the direct jump.

### Escape paths

In the K comparison reach the selected literal
by projections through J, stripping and taking
unary parameters. For a U use all d steps.
The only additional root on that left path
besides J can be Q₀ or Z. In the K comparison
these are unassigned. When positive weight
needs turning into an E index, use the
small-minimum route of §3 whose nonfinal
K's have first index >1 and second positive.

In the unary comparison use a formal inert
hole. Every selected target occurs on that
hole. A U above H on the route would have
the bare hole as parameter, so could not
contain the chosen occurrence. The same
holds for Z. Taking the parameter of a
smaller U uses only active direct names on
the way since p≤H there implies that Z_{p−1}
has shifted index ≤H when present. Thus these
are actual projection paths with no later
root before the destination, also for the
two jumps at R=0. No change of parameter
on another, shorter path can invalidate this
test.

## 6. The decision and the missing case

Apply the [shortest-path lemma](2026-12-14-sole-uniform-shortest.md)
in the indicated order, using the inert case
above each finite ceiling. Free every assigned
name at or above the first stage that occurs
in the initial set. This is a finite interval
for each row, possibly empty. Use the deletion
argument at the end of §1.

After the K application also impose

    b ≤ max(f,p,N)+4h+10.

Both inputs fit. At a bounded E or F use the
height bound. At any other active positive K
use max(i−1,j,h), and at a unary name use
the bound in §2. The remaining K and Q
alphabets are finite. After the unary
application bound S by its maximum in both
inputs and all remaining active rule bodies
other than S, including zero as a candidate.
No S rule adds a larger index. These finite
restrictions preserve equality by common
reducts since they contain all forward uses
from the inputs after the deletions. Only
finitely many stack symbols occur, and the
remaining unary openings have the paths
required by [the finite lemma](2026-12-14-sole-uniform-spines.md).
This includes a U passing through a Z already
made free. Use that decision to finish.

At R>0 and A₀=C+G−R>0 both first openings
may require **both** larger bounds. An example
is the list after the first x

    (x x) (x y),   (x y) x,   (y y) (y (y x)),   (y (y x)) y.

Here C=A₀=R=G=1. At E_j the record (1,j+1)
comes from the first tree, and (j+1,0) from
the second. At F_i the record (1,i+1) comes
from the third tree and (i+1,0) from the last.
They are all maximal by direct inspection.
Thus the two roots can supply **the same two
absent labels**, in both applications with
the indicated shift. Neither intermediate
rectangle suffices for the displayed order.
This calculation by itself says nothing about
decidability at this tie. Can the two roots
be separated together? The [general problem](../research/questions/Q005.md)
remains open.
