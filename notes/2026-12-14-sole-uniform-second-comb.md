# A second pure y argument

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](2026-12-14-sole-uniform-projection-route.md) · ordinary proof for review

**Statement.** For one letter

    P x y = x A,       A = y x V₂ … V_d,       d≥2,

allow **at every position** an arbitrary tree without
x x or y y, or a pure right comb of either variable.
Then full untyped βη equality of any two closed P-trees
is uniformly decidable, even on two divergent inputs.

Only V₂=Y_u=y^u y, u≥1 is new relative to
[the diagonal proof](2026-12-14-sole-uniform-diagonal.md).
Use its definitions, including h, X_t, Y_t, A*, S,
Q, Z, K, E, F, b and the special D at d=2. We give
all the changes. Two new problems are linked. F_i
can reach K(i,u) with one small coordinate, and
the second product in a Z rule now uses n_u. They
lead to the same extra term in the bound. Define

    C = max({0} ∪ {v | (x^v y) x occurs in a V}),
    R = max({0} ∪ {v−1 | (y^v x) y occurs in a V}),
    ρ = max(R,C−1).

Here C replaces the notation for an absolute bound
in the previous proof. A choice with C≥2 requires
a mixed argument with an x y bottom.

## 1. Products

All products and openings of §1 there remain in force.
The two-nonstack calculation is unchanged. At a left
stack n_j and nonstack b the layers have first product
b · n_t, t<j, rigid, followed by the rigid Y_u on b.
At a positive right stack n_j the recursive calculation
uses A*(a,n_j) with a nonstack. Its first product is
σ H_j(a). Its second operand Y_u(n_j) starts at
σK(j,j) and has one prefix, using the already proved
left order for further copies. Thus the second product
has two nonstack inputs and is a J with left child
H_j(a). The new constants are still diagonal through j.
Right zero products still use direct clauses only.

In A*(a,n₀) for nonstack a the first product is σa.
The second is (σa) · n_u, a rigid result whose
exposed left child is stripped a. Thus Q₀ and Z
may introduce positive Q and diagonal K, all through h.
The other bounds on K and Q are unchanged. The pure
Y at a positive K(i,j) always supplies a prefixed
nonstack. The second product is rigid with left child
K(j,i−1), including at d=2 and i=j=1 when the first
product has an extra prefix. In F_i the first two
products give n_i and σK(i,u). At d=2 use the
nonempty outer H for i>1 and the special D rule at
i=1, now A*(n₀,n_u). The root and representative
checks of §1 therefore apply, including both
directions for [C121](../research/claims/C121.md).
We drop the claim about principal paths in unary
templates. For example, the second product in
A*(r,n_j) at j>0 can have on its right a term
containing r whose left path instead enters a
ground sibling. Use [the new finite lemma](2026-12-14-sole-uniform-projection.md)
at the end.

## 2. A small minimum can persist

Write c₀=4h+7. Use the observations and local extraction
of [§3 of the diagonal proof](2026-12-14-sole-uniform-diagonal.md#3-local-extraction-survives-the-small-numerals)
with C there set to c₀. Here are the checks.

* Every Q, Z or S opening still adds at most diagonal
  constants and respects any b bound at least h.
  At i>1,j>0 the positive supports and the b bound
  are unchanged. At E_j the pure second argument
  contributes only diagonals, leaving the height
  bound and the bounds on positive off-diagonal pairs
  intact. At F_i, i>1, add K(i,u) to the positive
  possibilities. All other positive pairs there
  satisfy |2(p−q)−1|≤c₀. At F₁ the old small bound
  2h+2 still suffices. Thus after the most recent K
  opening, a positive literal K(p,q) with minimum
  >u, maximum above both input bounds and absolute
  quantity >c₀ still forces the entire off-diagonal
  support to lie in that pair and its swap.
* Starting on a diagonal and following left, every
  positive pair either satisfies the absolute bound
  c₀ or has minimum ≤u. Both alternatives persist
  at the left transition to K(j,i−1) while positive.
  Every F opening supplies only such pairs.
* The blocks have an extra star at position two of
  the argument list. In a layer with a nonstack at
  y the Y_u there is rigid, and at a positive pair
  the second product still gives the final star in
  the short part. F_i goes next to K(i,u) at di−2
  for i>1. For d=2 the last entry of the initial
  block sequence changes to a star at the prefixed
  operand, as in the short proof. The next run of
  index i now starts at the literal K(i,u).
  All the run positions used in extraction hold.
* In the safety argument a pure Y at a positive
  stack j uses the left order at j on the prefixed
  diagonal, yielding a member at level j. Its product
  with the first prefixed result is on two nonstacks.
  In Q₀,Z at a parameter safe at zero, multiplication
  on the right by n_u preserves safety since u≤h
  and B_u allows every singleton. The source heights
  and count of pieces stay the same.

Thus use the same a,s,L and local window, allowing
a positive K of maximum ≥s only if its minimum is

    ≤u     or     ≥a.

Stop again at K(a,J) for J≥s. The new small minima
remain small after the two possible transitions of
an ordinary positive pair. From E_j every large
positive pair has minimum at least j if off-diagonal,
and from F_i the only new alternative is K(i,u).
This proves closure before a stop. Without x y in
the mixed arguments the absolute bound enlarged for
the inputs, or a small minimum, persists at every
positive literal. Otherwise the selected x y is
in a mixed argument after position two. Use the
route of §4 of the diagonal proof. Every invocation
of extraction there gives minimum >u, so both
off-diagonal support and the contradiction on the
left from a diagonal use exactly the checks above.
In particular K(J,a−1) is still forbidden. This
proves the positive deletion.

## 3. Bounding the column together with the small minima

For i≥k=s+2h+10 let T_i allow the surviving positive
region and impose

    F indices ≤ i+ρ−1,
    max(p−1,q) ≤ i−2 at a positive pair K(p,q) of minimum ≤u.

In T_i every E_j has j≤i−2. An E_j gives F indices
at most j+C. Indeed on x=0,y=j the mixed numerical
operators contributing a zero-column literal are
x^v y. The first product supplies F_j. When C>0
the bound j+C is attained. Positive off-diagonal
records with small minimum here require j≤u so have
bounded size. At F_l with l<i the F bound follows
from l+R≤i+ρ−1 for l>1, and the small rule separately.
The new K(l,u) has weight at most i−2. Any other
positive off-diagonal successor with small minimum
requires l≤u+1 or the small rule.

Between two positive pairs with first index >1 at
the source, the weight cannot grow at the two
off-diagonal successors. A newly small minimum from
a larger one requires a source below s, since on
maximum ≥s a minimum ≥a could only fall to a−1.
Small diagonals meet the weight bound automatically.
Unary rules respect all these restrictions. Thus every
unmarked rule at stage i, meaning also every F_l
with l<i, preserves T_i.

When ρ=0 these bounds close directly. For ρ>0 assign
F_i at stage i. Its opening lies in T_{i+1}, by
the same inequalities with the index increased.
There is a path within T_{i+1} to F_{i+ρ} without
an intervening F.

* If R=ρ use the direct jump of the diagonal proof.
* Otherwise C−1=ρ>0. Visit K(i,u), take the
  successor K(u,i−1), then use x y to decrease
  the first index to one. From E_{i−1} take the
  selected record F_{i−1+C}. Each intervening
  positive pair has weight at most i−1 and
  minimum ≤u. This works also at u=1. Visit a
  literal in a rule by following a syntactic copy,
  with no other constant root en route.

The [finite-proof descent](2026-12-14-sole-uniform.md#5-the-other-two-finite-bounds)
therefore applies. Earlier rules preserve T_i and
the endpoint is absent from T_i. All intermediate
positive roots are unassigned. Descend from a ceiling
on the F rules used in a hypothetical finite proof,
excluding each higher F before the endpoint, reusing
a proposed unequal representative at returns.
This permits deletion of F_k through F_{k+ρ−1}.
As before b≤b₀=k+ρ+2h+3 now suffices, since the
remaining E indices are below k, positive ordinary
openings respect max(i−1,j,h), and Q₀,Z add only
diagonals or Q through h. Keep only this finite set
of K and Q rules, leaving the marked constants inert
and all Z and S rules in force.

## 4. The second origin of a large Z

Set H=d+h+2. In a mixed product with n_j on either side
and a nonstack of prefix count p, every new positive
Z index is at most

    max(H,p+C−1).

Use induction first on j, proving the left order before
the right order as in §1. At j=0 only the right order
can introduce Z and the bound is immediate. In
A*(n_t,b) at t<j and t positive the only unbounded
prefix count p is at the leaf b. Every nonleaf
nonstack has at most one prefix. A new mixed call
uses level t and count p or at most one. This
includes the later products in a pure X on n_t.
All other products between nonstacks or in pure Y
add no Z. At t=0 the chain x^v y can have p+v
prefixes. If applying it to x gives a positive
Z, its index is p+v−1 with v≤C, including v=0.
At p+v=0 it gives J and at p+v=1 it gives Q₀.
Other counts are bounded by h
on the mixed tails. An X on zero gives n_v and is
appended to a rigid head. In H_j only the first
layer sees the original p. In the right order at
positive j the recursive calculation of A*(a,n_j)
uses a with one less prefix, the left order at j
just proved, or direct clauses. A pure Y on n_j
uses count one after its bottom. This proves the
bound by the same inner induction on prefix count.

Every Q rule adds Z only through H, including Q₀
where the second product is Q_u on a rigid parameter.
At Z_m(z) put a=σ^m z. The right child is c₀ where

    c_m=A*(a,n₀),     c_i=A*(σ^i z,c_{i+1})   for i<m.

These expressions are on a rigid parameter z. In
c_m the second product is

    (σa) · n_u = a · b,        b=A*(a,n_u).

It introduces Z through max(H,m+C−1) by the preceding
calculation applied inside b. Other mixed arguments
in c_m give Z through max(H,m+R) as in the diagonal
proof. The other layers and S openings introduce no
Z. The new bound is therefore max(H,m+ρ).
If ρ=0 this already yields a finite range by taking
the maximum of H and the Z indices in the inputs and
retained K definitions.

## 5. Observing prefixes instead of adding distances

For ρ>0 we will separate high Z rules. In this step
use the left child at every exposed J. Thus unary
names have their parameter as left child. This is
independent of the semantic projection in the final
finite comparison. At every step record the prefix
count of a nonstack right child, or a star for a
stack. These observations are invariant under equality.
Unless it ends at an inert constant, a left path
eventually follows the fixed paths from K to K,
since each other step takes a literal subterm.

Compute P₀ as the maximum of zero and the observed
counts from each active retained K to the next
literal K. Each of these finitely many paths is
finite, even in the system with all Z and S. At
a unary position compute the right child once
for its observation, then go left to the literal
parameter. Consequently a rigid r equal to a
proper context on r along whose left path one
returns to r after a positive finite number of
choices has **all** its counts ≤P₀. Its observations
repeat periodically by projection and eventually
satisfy that bound.

For a rigid value on z speak of its length to z
or to a ground K along this syntactic left path,
ignoring any initial prefixes. The right child of
Z_m has length

    λ(m)=dm+d−1

to its parameter. The second product of c_m has
that parameter on the left, the remaining d−2
products append J's, and the other layers each
add d. Moreover its observation at offset di+d−1
is i for 0≤i<m. Indeed the first product of each
such layer has rigid operator c_{i+1} and right
child σ^i z. Offsets start at zero.

Put

    D₀=(d+h+u+5)^3,    B=10(P₀+5)(d+h+u+5)^4.

Choose m₀>2B+10 above all Z indices in the inputs
and retained K definitions. In particular for
m≥m₀ the last of the displayed observations is
m−1>P₀ at offset dm−1>2B.

**Exclusion test.** At a rigid intermediate position
on parameter z suppose that after substituting a
rigid r it matches Z_m(v) for some v. The right child
must be rigid. If it reaches a ground K in at most B
left steps this is impossible, by the observation
at dm−1. Otherwise suppose the two children lead
to z at lengths s,t respectively, t≤s+B. Assume
also that if s>B then among the last B steps of
the left child's path to z there is an observation
>P₀. Such a match is again impossible.

Indeed the left child equals v after substitution.
Thus the right child on r equals the right context
of Z_m on the left child. Project t steps. This
equates r to the remaining context on r, with

    λ(m)+s−t ≥ λ(m)−B > B

steps to r. The periodicity bound applies. If s≤B,
the projection used at most 2B steps and left the
observation m−1 on this path. Otherwise the last B
steps of the left child's path survive, again giving
a forbidden observation. The test is over the system
before putting a ceiling on Z rules. It does not use
distance additivity for contexts introducing ground
literals.

## 6. Following a selected occurrence

Here are detailed checks for the path to Z_{m+ρ}(z)
from Z_m(z) when m≥m₀. We will pass only through
unary roots of smaller Z index, except for the
endpoints, and through no constant root. At any
intermediate match to Z_m the exposed left child
will be z. This last assertion is conditional on
a match, and remains true on substituting arbitrary
rigid r.

### Length bounds used on the path

Call a sequence of applications of A* on two
nonstacks a sequence of layers when its entries are

    v_p=v,    v_i=A*(σ^i w,v_{i+1})    (0≤i<p)

for rigid w, with v nonstack. We need a sequence
only when stripped v and w each lead to z in at
most D₀ steps and v has at most D₀ prefixes.
Here are the bounds used when following the d
left choices per layer.

* In each layer let a′ be the length of its operand
  to z. Every spine product has left child of
  length ≥a′ and ≤a′+d. After the first product the
  right arguments have stripped lengths bounded by
  h+max(a′,D₀). This follows by height induction
  because products of two nonstacks add one to the
  stripped operator length and the new S has that
  same effect. At the first product the right length
  is at most D₀+dD₀, by the formula for two nonstacks.
  Only v itself may have prefixes in operator position.
  Thus t≤s+B throughout.
* If a left child here has length s>B, then there
  are many full layers still to traverse. In fact
  s≤dp+D₀, so p−2>P₀ and the path includes the
  entire layer of index p−2. If it did not, at most
  2d+D₀ steps would remain. In that layer the first
  product has rigid operator v_{p−1}, even when v
  was prefixed. Its right count p−2 occurs within
  the last D₀+2d steps to z. The test in §5 therefore
  rules out every match to Z_m at these positions.

We also use ordinary mixed argument trees of height
≤h at assignments z with any number of prefixes and
one stack n_j, 0≤j≤u, in either order. Every mixed
nonleaf then leads to z, at stripped length at most
h(d u+1). This follows by height induction. A stack
on a nonstack adds dj steps, a nonstack operator
adds one, and a zero operator adds none. A pure comb
on the nonstack adds at most h. A pure comb on n_j
is a stack at zero, and otherwise leads to a diagonal
after at most hd u steps. Thus the values b, c_m
and A*(n_t,a), t<u, have lengths to z at most
d(u+1), by their initial products. In b the first
product supplies H_u(a) and the next exposes it
as left child. In A*(n_t,a) use the stripped left
child of a · n_t. Each such length is <D₀.

### Choosing the argument

Start with right and dm left choices through the
layers c_i. The layer bounds apply with w=z and
v=c_m. We are now at c_m.

* If R=ρ, take the selected (y^{R+1} x) y
  in a mixed argument at position ≥3. Go left to
  that position and right into the argument.
  Before turning, the children have the short
  lengths just estimated, with a possible ground
  right side or stack. Thus §5 applies.
* Otherwise ρ=C−1>0. Go to the second product of
  c_m. Its left child is z, so a return is allowed.
  At this J take right and dm left choices through
  the layers of the product a · b to reach b.
  Here w=z, v=b is rigid and the layer bounds
  apply. In b go left to H_u(a). At the second
  product the left child is H_u(a) and the right
  child is A*(H_u(a),σG), where σG is the value
  of Y_u(n_u). The latter right child leads left
  to G in d steps, then to a ground K in at most
  hd u further steps. The other arguments use
  the short bounds above. Thus §5 applies up to
  H_u(a).
* At H_j(a), starting at j=u, take d(j−1) left
  steps to A*(n_{j−1},a). At j>1 select an x y
  bottom in a mixed argument and reach its stripped
  value H_{j−1}(a), removing the prefix of σH_{j−1}(a)
  if still present. Repeat.
  Such a bottom exists in (x^C y) x. At j=1
  instead select the whole (x^C y) x. The value
  is Z_{m+C−1}(z). In each H_j the preceding
  layers, if any, are A*(n_t,b′) on rigid b′.
  The operand lengths are at most d(u+1)+du.
  Their first right child is a stack. The other
  arguments have length at most d(2u+1)+h(du+1)
  to z or at most hd u to a ground K, or are
  stacks, by the same height induction. In the
  innermost layer take the selected argument after
  position two, with the short bounds just given.
  This verifies §5 for the spine positions also
  when a is prefixed.

### Inside each selected mixed tree

It remains to justify the actual route inside a mixed
argument, including those used for descending j.
All products inside the tree use the ordinary clauses.
Go down to the designated subtree, stripping prefixes
as needed. A subtree containing the selection has
at most h+1 prefixes. At positive stack index this
follows since the selection is in a nonleaf and a
left stack contributes just one. At zero the only
large counts are chains of zero operators ending
at the nonstack variable. No such chain contains
the selected application with a stack on the right
in the two zero-index selections.

* At a stack operator n_t take dt left steps after
  stripping. At zero this just enters the operand.
  Otherwise the H_t layers use the bounds for
  A*(n_j,b′) above with initial stripped operand
  length ≤h(du+1). Even at the first product
  on a prefixed operand, the exposed right child
  has short length as detailed below.
* At a nonstack operator applied to a stack n_t
  with the selection inside the operator, take
  one left step. At t>0 the operator has at most
  one prefix. When rigid the right child is the
  stack. With one prefix the name Q_t on w exposes
  A*(w,n_t), of length at most d(u+1) above that
  of w. At zero an operator with q>0 prefixes
  gives Q₀ or Z_{q−1} and q≤h+1. Its exposed right
  length is at most d(h+2) above that of w. This
  checks also the first product b′ · n_j in the
  preceding bullet. For positive j a prefixed
  operand of H_t has at most one prefix, and at
  zero it has at most h+1. Thus all these lengths
  satisfy §5, including any inner H layer.
* At two nonstacks with operator σ^p w and operand
  v′, go left for the operator. For the operand
  go right and dp left, stripping at p=0 as needed.
  At the initial product the left child is w. If
  w=z, a return is allowed. Otherwise p≤h+1,
  because at positive stack all nonleaves have
  at most one prefix and at zero the only exception
  strips to z. Hence the right length is at most
  h(du+1)+d(h+1), giving §5. On the route into a
  selected operand the layer bounds apply to v′
  since it contains the selection. These bounds
  allow p to be arbitrarily large.

In these short applications every length or bound on
the difference is less than B by its definition.
At the last zero-index selection (y^{R+1}x) y or
(x^C y) x the operator has the required large number
of prefixes on z and the stack on the right is zero.
The target value is precisely Z_{m+ρ}(z). All visits
before this last one satisfy the stated requirements.
The only potentially large-index names off the route
are irrelevant. Products on rigid parameters commute
with substitution, so the argument holds for every r.

## 7. Cutting the unary rules

For each m≥m₀ impose the bound m+ρ−1 on Z and allow
all S, keeping the K and Q bounds of §3. Every Z rule
below m preserves this set by §4. All other active
rules apart from the high Z preserve it too. The
path just proved fits the set for m+1. Use the Z
descent of [§5 of the diagonal proof](2026-12-14-sole-uniform-diagonal.md#the-case-r0)
or Appendix C of [the length paper](../paper/length.tex).
The exclusions in §§5–6 apply before imposing a proof
ceiling, hence under it as well. At a possible return
to Z_m the left child on the path is the original
parameter, so equality of the parameters follows even
under the ceiling by projection. This proves separation
of Z_m,…,Z_{m+ρ−1} at m=m₀ and permits making them
free, exactly as in that proof. Neither descent requires
the algorithm to know a ceiling.

For either value of ρ, compute the maximum S index
in all retained active templates and inputs, or zero.
S_q introduces only S through q. Apply the
[finite comparison with a choice of projection](2026-12-14-sole-uniform-projection.md).
Its only requirement on the shape of active unary
openings is J with the parameter on the left, valid
also for S. This gives the claimed uniform decision.
A nested pure comb in a larger mixed argument can
behave differently from one supplied directly.
The general [one-letter question](../research/questions/Q005.md)
is open.
