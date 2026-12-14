# An arbitrary nesting of y y

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](2026-12-14-sole-uniform-nested-route.md) · ordinary proof for review

**Theorem.** Consider

    P x y = x A,       A = y x V₂ … V_d,       d≥2.

Each V may be any application tree on x,y **without a
subtree x x**, or a whole pure right comb X_t=x^t x.
There is one algorithm given this syntax and two finite
nonempty trees on P deciding full untyped βη conversion
of the translations, including two divergent inputs.

Here a⁰b=b and a^{t+1}b=a (a^t b). Earlier results cover
d=1 and the second leaf at d=2. Dispatch
all-leaf lists at d≥3 to the [earlier decision](2026-12-14-sole-uniform-guide.md). We use the
[diagonal proof](2026-12-14-sole-uniform-diagonal.md),
the [second comb](2026-12-14-sole-uniform-second-comb.md)
and the new [shortest-path lemma](2026-12-14-sole-uniform-shortest.md).
Use the notation of the diagonal proof. For the remaining
cases h=max(height of V₂,…,V_d)≥1.

## 1. Arbitrary occurrences of the square

In computing A* use the S replacement at **every**
bottom y y. This is a test on the syntax of the given
body. The ordinary product remains unchanged, including
the double prefix and special D at d=2. Below a small
K means one with both coordinates ≤2h+2.

Here are the checks of the algebra.

* At two nonstacks every nonleaf value is rigid.
  At a square y y on a prefixed input σ^p r use S_p(r),
  opening to the ordinary product. The induction on
  maximum then sum of prefix counts in §1 of the
  diagonal proof applies to every other product.
* At a nonstack and a positive stack, every nonleaf
  body subexpression is a nonstack with at most one
  prefix. At a stack square use σK(j,j). At a square
  on a nonstack use S or J. Other products use the
  two orders as in the diagonal proof. More explicitly
  the left order n_j · b for j>0 computes the layers
  A*(n_t,−) at t=j−1,…,0. Their first product is
  rigid. At t>0 use both mixed results at smaller
  stack indices. At t=0 no nonleaf in an argument
  can be a stack except in a whole X_v. Such an
  argument supplies n_v to an already rigid operator.
  The right order at j>0 first uses n_j · a on
  a nonstack a, then a second product of its result
  σH_j(a) with a stack or a nonstack. This is rigid.
  Recursion on the right order with n_j decreases
  the operator prefix count at a leaf and uses the
  direct clauses at a nonleaf operator. Thus the
  product inductions are well founded. They give
  the same left children, and only new diagonal
  literals through j in the mixed products. Any new
  stack or Q index is at most max(j,h).
* In A*(a,n₀) for a nonstack a the only numerical
  subtrees are pure y combs y^v y with value n_v.
  Indeed the only zero result is a leaf y, and every
  other numerical result adds one to a numerical
  operand at such a leaf. Noncomb pure y trees may
  give ground nonstacks, using the mixed products
  just defined. Every new K has coordinates through
  h and all new stacks and Q indices are through h.
  In detail the only new stack pairs use the
  numerical values just described. Mixed products
  involving any of them add at most diagonals through
  h. Syntactic computation inside a pure y argument
  still uses ordinary stack products at y y.
  The second product of the spine, with operator
  σa, is rigid with stripped a on the left after
  exposure. This checks Q₀ and Z, without requiring
  the ground siblings to be on one particular side.
* At positive K(i,j), j>0, the first product is
  σK(j,i−1) except at the extra prefix of the short
  case E₁. The second always exposes that literal
  on the left and a nonstack on the right. At F_i
  it is n_i applied to the value of V₂. The third
  product if present, the outer H for i>1 at d=2,
  and the special opening A*(n₀,V₂(n₀,n₀)) at D
  give the same rigid roots as before. In the D
  opening that second assignment is a nonstack or
  a positive stack, since V₂ is a nonleaf. Expand
  a unary root of a K definition once. The same
  word representatives check the equations, since
  replacing each designated square by S realizes
  precisely its application on representatives.
  In the other direction the S rule recovers that
  application in the value congruence. Together
  with [C121](../research/claims/C121.md) this gives
  both directions as in §1 of the diagonal proof.

Use left descent through J and parameters, and the
exposed-child and prefix projections. A mixed product
retains the stripped nonstack input literally. A product
of two nonstacks retains both stripped inputs. This
follows in the same inductions, or directly using the
alternating layers on the right in the two-nonstack
formula. Introduction of an S preserves its parameter.

## 2. Large unbalanced pairs

For b take the largest K coordinate, stack index or
Q index, or zero. A unary opening preserves every b
bound ≥2h+2. Any new literals are small or diagonal.
At a K(i,j) opening with B=max(i−1,j) the b bound is
B+h+1, except at the possible D where 2h+2 suffices.
Evaluate the entire A on numerical assignments using
the [record test](2026-12-14-sole-uniform-mixed.md#2-records).
Zero applied to q returns q+1. Two numbers with
positive first coordinate give a record and a star.
A star propagates, retaining all records. In an ordinary
opening all records occur as literal K's. Extra K's
from mixed products, H layers or a unary compilation
are diagonal or small. At d=2 the double prefix still
records the same literal. For D itself use its separate
formula and height ≤2h+2.

Call positive pairs those with j>0. We use three facts.

1. For i>1 and j>0 all nonleaves on the two positive
   assignments are nonstacks. Thus the only possible
   off-diagonal literals are K(j,i−1) and K(i−1,j),
   the latter supplied by a bottom x y when present.
   The b bound here is max(B,h). In particular a
   diagonal from y y may be the **first** literal in
   a subterm.
2. At E_j or F_i, i>1 in the F case, large positive
   numerical subtrees are the positive variable with
   at most h+1 zero operators in front. All others
   are pure combs of the zero variable with indices
   through h. Thus positive records have minimum ≤h
   or absolute difference ≤h+1. At F₁ all sizes
   are at most 2h+2. At a large E_j the small variable
   is x. A positive stack can exit a pure X comb
   only as a complete argument to the spine after
   y x has already given a nonstack. It cannot be
   in a positive record. In particular every large
   positive off-diagonal successor of E_j has both
   coordinates ≥j.
3. In projections since the last K opening only
   small or diagonal literals are added. Thus a
   positive literal with minimum >2h+2 and coordinate
   difference >2h+2, above the input bounds, forces
   the source of that opening to have two positive
   assignments. Every off-diagonal literal other than
   small ones belongs to this pair and its swap.

For local extraction use [§3 of the diagonal proof](2026-12-14-sole-uniform-diagonal.md#3-local-extraction-survives-the-small-numerals)
with c₀=4h+7 as its absolute bound C, keeping
M,T,c,L there and m=max(b of both inputs). Enlarge
the last thresholds as follows.

    U=10(d+1)(h+2)L,
    a=100(m+h+c₀+c+L+T+U+10),    s=4a.

The blocks and short entries in the initial positive
groups are unchanged. At V₂ evaluated for F_i with i>1,
a numerical value n_t gives σK(i,t) in the second
product and a nonstack v gives σH_i(v). Thus the
second run and the d=2 changes still apply. Inside
arbitrary arguments at a positive stack level j a
bottom y y on the stack supplies a prefixed diagonal,
in R_j. On a nonstack at that level it gives S or J,
also in R_j. Here R_j and B_j refer to the safe traces
of the diagonal proof. At zero the additional stacks
are n_v with v≤h. Every B_v for v≤h permits all
singletons, so a safe context works at that level.
A new K is simply a terminal. These checks preserve
both mixed closures, the bound on safe pieces in
each source, and the extra piece for projections
before entering a terminal or the original parameter.
Thus whenever the smaller coordinate is ≥a−L−c−1
and the difference is ≥c₀+5, a matching rigid
projection has first left literal exactly a pair
at a group start among the first c groups, at
the correct offset. The shorter-index correction
using the next run is part of this test.

## 3. A bound on how soon a diagonal can interfere

Require a positive pair of maximum ≥s to have minimum
≤h or ≥a. Stop at K(a,J), J≥s. The input bounds and
§2 show closure up to a stop. From a larger minimum
on two positive assignments the decrease is at most
one, possible across the lower boundary only when
the first coordinate is a. A small minimum stays
small. At E or F the two alternatives of §2 suffice.
If x y is absent, at every positive pair the minimum
is ≤h or the absolute quantity |2(i−j)−1| is at
most max(2m+1,c₀). Indeed the only ordinary positive
off-diagonal transition is then the swap preserving
that quantity. No stop can be reached.

Suppose x y occurs and a reached stop K(a,J) equals a
different term t reached before or at these stops. Use
full equality for this comparison. Extraction as in
[§4 of the diagonal proof](2026-12-14-sole-uniform-diagonal.md#4-the-positive-stop)
excludes the initial pair at offset zero and the
forbidden K(J,a−1). All nonsmall, off-diagonal
literals of t belong to the first literal and its
swap. They have maximum <J, minimum ≥a−c−1 and
difference ≥c₀+5.

Follow L copies of x y from K(a,J) to K(a−L,J)
in the **full** system. From K(v,J) enter the
selected mixed argument through the outer H layers
and the spine. For a selection at slot two take
right and d left at the second product, otherwise
take right at the selected argument. In the tree
at positive assignments, enter the stripped
nonstack operand of a stack n_i by di left steps.
At a nonstack operator go left into it or take
right and dp left to enter the operand, with p
the operator prefix count. Strip remaining prefixes.
These are the routes in §4 of the diagonal proof.
All nonleaf source results have at most one
prefix. The length of this entire path is ≤UJ.
Indeed each copy uses at most d(v−1) steps through
the H layers, 2d+1 on the spine and at most
(h+1)(dJ+2) in the selected tree including the
stripping. The first left literal from any rigid
intermediate point is now **either** one of the
two ordered assignments K(v−1,J), K(J,v−1), **or**
a diagonal. For the latter possibility, the
selected x y may be behind a y y operator. Each
turn of the route just described leads left to
the first literal of one of the source nonleaves.
At the bottom those are exactly the stated options.

Project equality from t along this path. At a first
K to be opened on that side, a nonsmall off-diagonal
literal is impossible. Applying extraction with that
literal as target, the route term would have first
literal unbalanced and of maximum <J. Neither of
the options above has both properties. The same
holds at the endpoints of each copy.

Here is why opening a small or diagonal K on that
side is impossible too. At the final endpoint,
extraction against K(a−L,J) requires in the opposing
term a literal with

    maximum ≥ J−c,   minimum in [a−L−c−1,a−L].

Trace its origin backwards along that side up to
the proposed small or diagonal start. Put N=⌊J/4⌋.
At each of the first N backward steps the pair
has minimum ≥a/2 and difference >2h+2. Indeed a
backward step from such a pair increases one of
its coordinates by one, up to order, by §2. Its
difference after t steps is at least J−c−a−t.
The estimates hold by induction since J≥4a.
Neither a unary opening nor a small or diagonal
start can supply this occurrence. Hence there must
be at least N consecutive K openings in this suffix,
each on two positive assignments with both indices
at least a/2.

Between each two of these openings at least a/2
steps are necessary. At the earlier K(i,j) opening
the inner A on two positive assignments is rigid.
Before reaching such an off-diagonal literal, each
of the i−1 outer H layers costs at least one step.
Indeed on an opaque rigid hole a layer introduces
only small or diagonal constants, even on further
projections before the first K. Thus a route to
the stated **next** K must enter an intact copy
of the hole. The first index i is one plus an
index of the next pair, so i−1≥a/2. We have not
charged the last opening for entry into its
literal, which may only be in the final support.
The lower bound (N−1)a/2 exceeds UJ by the
thresholds. This contradicts the length upper bound.

Thus no K opens on the other side. Its off-diagonal
support outside the small range cannot increase.
The initial minimum ≥a−c−1 contradicts the final
requirement ≤a−L. The positive stops can now be
made inert by common-reduct induction.

## 4. Numerical records with a small coordinate

Let ε say that x y occurs in A. For a positive
K(p,q) of minimum ≤h use the weight

    w(p,q) = max(p−1,q)          if ε,
             max(p−q,q−p+1)     otherwise.

When p>1 it never increases at an ordinary
positive off-diagonal successor. Use a separate
bound at E. For instance V₂=y (x y) at E₂
supplies K(2,3), of weight 3. The swap preserves the
second formula. Such a pair can reach E_w without
a previous E or F. With ε, swap first if p−1>q,
then decrement the first index to one. Otherwise
keep swapping. All these steps retain a small
minimum and the sum decreases to E in the latter
case.

Write C=max({0}∪{v | (x^v y) x occurs in A}).
At E_j every F index is ≤j+C up to the fixed
small exceptions, and F_{j+C} is present.
Indeed the numerical operator before zero x
must be x^v y, with y x on the spine available
at v=0. A pure X_t is a right comb and gives
only a number at zero. If ε fails then C=0.

For F_i use the record test on all of A with
x high, y=0. Write P_p for a high numerical
result i−1+p on assignment at i. Its source
is y^p x. The other numbers are 0 through h
from y^t y, including a y leaf at t=0.
Run the test symbolically, with a left zero
adding one to either kind of number. Both
coordinates high gives a balanced record and
both low a small one. With just one high entry
the table gives all the unbounded alternatives.

| Record | Contribution | Value if ε | Value otherwise |
|---|---|---|---|
| (P_p,0) | F subscript minus i | p−1 | p−1 |
| (P_p,t), t>0 | w minus i | p−2 | p−1−t |
| (t,P_p), t>0 | w minus i | p−1 | p−t |

These identities hold for i≥2h+5 by the two
weight formulas. They include the second product
on the spine, whose operator is P₁ at F_i.
Take R as the maximum of zero and all first-row
entries. Take G as the maximum of −h−2 and all
entries of the last two rows. Set

    ρ=max(R,G+C).

The default −h−2 cannot give a positive ρ.
Choose k=s+10h+20. At stage i≥k, within the
positive restriction allow F indices ≤i+ρ−1
and positive weights ≤i+G−1 at minimum ≤h.

Here are the closure checks. Small rules of
indices below 2h+5 are safely below both
thresholds by the height bounds. At an allowed
E_j, j≤i+G−1, hence j+C≤i+ρ−1. Any large
positive pairs it supplies have both indices
above h, except for small pairs from j≤h.
At F_l with l<i the table gives l+R≤i+ρ−1
and l+G≤i+G−1. At all other active positive
rules use the weight inequality. First entry
into the small-minimum region from above h
requires maximum below s. A new diagonal
with minimum ≤h is small. Unary openings add
no other large literals. All these rules
therefore preserve the stage. When ρ=0 the
bounds close without further stops.

If ρ>0 the F_i opening fits the next stage
and has a path to F_{i+ρ}. For R=ρ use the
selected first row. Otherwise visit a literal
of weight i+G, continue to E_{i+G}, then take
the selected F_{i+G+C}. No other F is needed.
Use the [shortest-path lemma](2026-12-14-sole-uniform-shortest.md)
for this single-symbol assignment and stop
F_k through F_{k+ρ−1}. In either case impose
b≤b₀=k+ρ+|G|+4h+10. This includes the inputs
and is preserved by the remaining rules by
§2 and the finite E,F bounds. Thus only
finitely many K and Q rules are needed.

## 5. The same table bounds the unary rules

Put H=6h+2d+20. Use a rigid hole z. When recording
**new** Z symbols of a product ignore those already
inside its opaque nonstack arguments. Products on
two nonstacks add none. For j>0 put

    a_j = C−1   if ε,     −j otherwise.

On a nonstack σ^p z the following table gives a
number f. Every new Z index is ≤max(H,f).
Moreover every new Z with index >H is directly
on z, and if f>H a literal Z_f(z) occurs.

| Product | f |
|---|---|
| n_j on the left, j>0 | p+a_j |
| n_j on the right, j>0 | p−1+a_j |
| n₀ on the right | p−1 |

On the left n₀ simply adds a prefix. The zero
right row is a direct product clause, using Q₀
when p=1 and J at zero.

**Proof.** Use the mixed induction. At n₁ on
the left compute A*(n₀,σ^p z). Every nonleaf
argument subexpression except the separate
X_t combs is a nonstack. The only chains
with unbounded prefix count are x^v y. Their
stripped value is z. At a right x they give
index p+v−1 when positive. All other prefix
counts are at most h in the tails, since
only a left x adds one. The first product
y x supplies v=0. A pure X_t gives n_t
attached to a rigid head. This yields the
first row at j=1 including C=0.

At j>1 start with A*(n_{j−1},σ^p z). Both
assignments have positive stack index or
nonstack sort, and all nonleaves have at most
one prefix if nonstack. A new large Z can
come only from applying the stack and the
nonstack leaf to each other. A nonleaf with
at most one prefix in a mixed pair contributes
at most max(H,1+C), and two nonstacks add
nothing. A pure stack square is diagonal.
The x y bottom when present gives p+a_{j−1}.
The mandatory y x gives p−1+a_{j−1}. Their
largest contribution is exactly p+a_j.
Every occurrence survives, including through
the remaining layers on rigid operands.

At a positive stack on the right the direct
cases p≤1 are below the threshold. At p>1
evaluate A*(σ^{p−1}z,n_j). The first product
now uses the left order at j and gives
p−1+a_j. A bottom x y uses the right order
at a smaller prefix count and cannot do better.
Again all other new mixed calls use nonleaf
prefix counts at most one, or are on two
nonstacks. The final product has two nonstack
inputs. This proves all assertions. The same
bounds apply on substitution of any rigid
value for the hole, as counts of new names.

Every Q on a rigid parameter adds positive Z
only through H. At positive stack use the
preceding induction with the nonstack leaf
rigid. At Q₀ use the next calculation with
m=0. In the opening of Z_m(z) it suffices
to examine A*(σ^m z,n₀), since all preceding
layers apply two nonstacks. The numerical
subterms there are exactly the low numbers
from §4. A high numerical P_p from §4
corresponds to σ^{m+p} z. At every other
nonstack subterm of the original source
the prefix count is ≤h+2. Indeed only a
left zero adds a prefix to an operand,
and a positive stack on the left gives at
most two directly. This includes pure y
trees evaluating to nonstacks. A mixed
call with such a bounded count gives only
indices through H.

Use the same three kinds of records as in
§4, with the high term now prefixed. The
table just proved gives precisely the
following candidate indices above H.

| Record | Value if ε | Value otherwise |
|---|---|---|
| (P_p,0) | m+p−1 | m+p−1 |
| (P_p,t), t>0 | m+p+C−2 | m+p−1−t |
| (t,P_p), t>0 | m+p+C−1 | m+p−t |

The first row is m plus its old contribution.
The other rows are m plus their old contribution
plus C, with C=0 in the last column. Two high
entries now give two nonstacks and no further
Z. All entries above H are attained and are
on z. Thus every new Z index is ≤max(H,m+ρ),
and whenever m>H and ρ>0 the opening contains
Z_{m+ρ}(z). A Z above H has no further Z
inside its formal parameter.

## 6. Decision

Choose m₀>H above every Z index in the inputs
or retained K definitions. When ρ=0 take Z
indices below m₀. Otherwise at m≥m₀ restrict
them through m+ρ−1 and allow all S. This
set is preserved except at Z roots of index
at least m, by §5. On a formal parameter
the literal Z_{m+ρ} in the opening of Z_m
can be visited without a later Z root en
route. Indeed no such later Z can be its
ancestor by the parameter conclusion of §5.
Use exposed children at J, strip prefixes
and take the left child at intermediate
unary names.

The [shortest-path lemma](2026-12-14-sole-uniform-shortest.md)
makes Z_{m₀} through Z_{m₀+ρ−1} free at the
initial stage. This avoids a length comparison
at intermediate positions carrying a ground
left child. In particular it is harmless if
several zero or positive rises occur together.
Now bound S by the greatest index in the
inputs and active finite definitions, or
zero. Its own rules add no higher index.
Apply the [finite comparison](2026-12-14-sole-uniform-projection.md)
with arbitrary right sides. This proves both
answers uniformly with no proof ceiling
supplied by the algorithm.

This leaves open, among others, repeated
x on an internal branch. For instance at
(x x) y the mixed calculation for n₁ on
a nonstack b can ask again for n₁ on b.
Its self-dependence is different from
multiplying two copies of a prefixed
nonstack. The unrestricted [one-letter
problem](../research/questions/Q005.md)
remains open.
