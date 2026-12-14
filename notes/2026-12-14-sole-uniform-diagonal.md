# Pure right combs beside mixed arguments

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236#issuecomment-7695586363) · [route](2026-12-14-sole-uniform-diagonal-route.md) · ordinary proof for review

**Statement.** Take one letter

    P x y = x A,       A = y x V₂ … V_d,       d ≥ 2.

An argument V may be any of the following.

* A tree on x,y with no subtree x x or y y. This includes
  each leaf.
* A pure right comb X_u=x^u x, u≥1.
* At positions 3 through d, a pure right comb Y_u=y^u y,
  u≥1.

Here a⁰b=b and a^{u+1}b=a (a^u b). One algorithm given
this list and two finite nonempty application trees of P
decides unrestricted untyped βη conversion of the translations,
including two divergent inputs.

Assume there is at least one pure nonleaf argument. Otherwise
use [the earlier decision](2026-12-14-sole-uniform-guide.md).
Write h for the maximum height of V₂,…,V_d, leaves of height
zero. Thus h≥1. Let R be the greatest of zero and u−1 over
subtrees (y^u x) y in the V. Only mixed arguments can supply
a positive rise. We will adapt the
[local proof](2026-12-14-sole-uniform-local.md) and the
[two-position proof](2026-12-14-sole-uniform-short.md).
Two assumptions there are false here. Unary openings can
add literal constants. Also a literal can be much smaller
than the assignments in its source.

## 1. A syntactic name for self-application

Use the [basic products and rules](2026-12-14-sole-uniform.md#1-ingredients).
At d=2 use the double prefix at (1,0) and its separate D
definition from the two-position proof. In this case
V₂=X_u. Use S_q(r), q≥1, as a new unary name on a rigid
parameter. In this note a word stack is written P^i P.
In the body computation A* make just one change. In a
designated pure Y argument, when its variable has value
b=σ^q r with q>0, replace the **bottom** b · b by S_q(r).
Continue with ordinary products above it. On stacks and
rigid b just use the ordinary product. At all occurrences
of the body in the product clauses, H layers and openings
use A*. The new rules are

    S_q(r) → (σ^q r) · (σ^q r).

The right side uses the ordinary product. There is no test
of whether two given operands are equal. In particular an
arbitrary application of two prefixed values is still
evaluated by the ordinary product.

**Two nonstacks.** The result is a J with stripped operator
on the left. It retains both literal supports, introduces
no stack, K, Q or Z and introduces S only up to the maximum
of the input prefix counts. Induct in lexicographic order on
the maximum then the sum of those counts. For counts p+1,t
compute A*(a,b) with counts p,t, then multiply by a on
the left. Every nonleaf body subexpression is rigid.
At a bottom x x the new counts p,p have smaller maximum.
At x y or y x the sum drops with no increase of maximum.
At y y the new name or a direct J suffices. At all other
products of the body at least one count is zero. A possible
unchanged positive maximum t is now paired with zero instead
of p+1. The concluding product has counts p,0. These tests
prove the induction, including retention through the new
name since the stripped parameter is kept.

More explicitly, for rigid w and nonstack v,

    (σ^p w) · v = J(w,v₀),
    v_p=v,       v_i=A*(σ^i w,v_{i+1})     (i=p−1,…,0).

Each of these layers reaches its stripped operand by d
left steps, since its first product has that left child.
Thus S_q opens to J with left child r. On a rigid hole its
rule uses only that hole, J, prefixes and S through q.

**Mixed products.** With n_j and a nonstack v in either
order, the result is a nonstack retaining the support of
v. Any additional literals are K(t,t), 1≤t≤j. New stacks
and Q indices are at most max(j,h). With n_j on the right
the result is rigid with stripped operator on the left
after exposure. On the left n₀ adds a prefix, and n_j at
j>0 returns σ H_j(v), with H_j(v) rigid and having
stripped v after dj left choices.

For the induction prove the left order first at j.
For j>0 each layer is A*(n_t,b) on a nonstack b at t<j.
The first product b · n_t is rigid. Mixed arguments are
evaluated by the preceding stages and two nonstacks.
A pure Y is rigid. A pure X gives n_u at t=0 and at
t>0 starts from σK(t,t), applying n_t to a nonstack
thereafter. It is attached to an already rigid head.
All these statements use earlier stages. At a right stack
use the direct cases and, for j>0 in the recursive case,
compute A*(a,n_j) with a nonstack of smaller prefix count.
Nonleaf mixed arguments give nonstacks by induction on the
tree, using the left order already proved at j and induction
on the operator prefix count for a · n_j. A nonleaf
operator with at most one prefix uses a direct clause at
a right stack. Every nonleaf nonstack here has at most one
prefix. X is rigid. A pure Y starts with σK(j,j) and
uses the left order thereafter. It occurs only after the
second product, which is rigid because the first is σw
for rigid w and the second operand is n_j or a nonstack.
The last product a · A*(a,n_j) is on two nonstacks.
This proves the mixed assertions. In the Q₀ and positive
Z rules the only available stack in mixed arguments is
zero. A pure Y supplies n_u, attached directly to a rigid
operator. Consequently none of these rules adds a K or
a positive Q.

**Exactness.** The K rules are unchanged with A*. At a positive
K(i,j) the first product is σK(j,i−1) except for the extra
prefix at d=2 and E₁. The second product is rigid, exposing
K(j,i−1) on the left. At F_i the first product is n_i
and the second is σw with w rigid, apart from the separate
D rule at d=2. When d≥3 this uses a third product for
rigidity. At d=2 and i>1 use the nonempty outer H.
At D put v=V₂(n₀,n₀)=n_u. The opening A*(n₀,v) is rigid
by the positive second assignment. As before compile a
possible unary root of any K opening once to J.

Products commute with substitution for rigid parameters
since all tests use the sorts, prefix counts and literal
stack indices. In particular replacing a rigid value
by an equal one commutes with every product up to equality.
On values A* and ordinary evaluation of the same body
agree modulo the S rules by the bottom replacement. Thus
the previous product equations give the weak contraction
on every assignment, with the same double-prefix argument
at d=2. In the reverse direction represent S_q(r) by
the application of two copies of P^q applied to the word
representing r. This realizes the bottom replacement
directly. With the other representatives unchanged, the
product inductions give application, using the identity
for a stack on a word as before. The S equation now holds
on representatives too. The ordinary one-prefix K
cancellation and double-prefix check use
[C121](../research/claims/C121.md), applicable at every
d here. This proves both directions for full βη. The
common-reduct, projection and deletion arguments apply
with S among the unary names.

**Principal path in rules.** In a formal unary opening
on a rigid hole z, each rigid subterm containing z reaches
it by left or parameter steps. Here is the check for the
only new difficulty, ground subterms in Q. A mixed product
on an opaque rigid hole with any number of prefixes, and
a stack, has this property. Its stripped result contains
the hole. Use the preceding mixed induction. In a layer
A*(n_t,b) the first product leads to stripped b. All mixed
nonleaf arguments contain b after stripping, as do the
pure Y arguments. A pure X is ground and is appended only
to a rigid operator leading to b. In A*(a,n_j) the roles
of the pure arguments are interchanged. The first product
has stripped result leading to a. The second operand is
either a stack leaf or contains a, since a pure Y is
excluded there. Thus the second product leads to a.
Pure Y arguments appear only as ground siblings of a
rigid operator leading to a. For two nonstacks each
leading to z all new rigid subterms again lead to z,
by the first induction including the S case. This proves
the property under composition too, and explains the
position restriction on Y.

## 2. Which constants can appear?

Call K(i,j) diagonal if i=j. Distinguish the F column
j=0 and the positive pairs j>0. Write E_j=K(1,j) for
j>0. For a value let b measure the largest stack index,
Q index or K coordinate, with zero available. Ignore
prefix, S and positive Z indices.

By §1 a unary opening adds at most diagonal constants.
It preserves a bound on b of at least h. In K(i,j) put
B=max(i−1,j). Its opening has b≤B+h+1, with the single
exception D at d=2 bounded by 2h+2. Indeed the ordinary
record evaluation of a tail gives numbers at most B+h,
the first spine product at F_i gives n_i, and the mixed
products and compiled unary exposure respect these bounds.
In D use height ≤2h+2 for its source.

Here are the stronger bounds we need.

1. For i>1 and j>0 all off-diagonal literals belong to
   K(j,i−1), K(i−1,j). The second is supplied by an x y
   bottom in a mixed argument when the indices are distinct.
   All K coordinates are ≤B, and b≤max(B,h). Every nonleaf
   on two positive assignments is a nonstack. Thus the only
   stack pairs are the bottom pairs and the first spine
   product, with extra diagonals from §1.
2. At E_j and at F_i with i>1, every positive off-diagonal
   literal has both indices in [B,B+h+1]. A mixed argument
   has the earlier numerical test since it contains no equal
   bottom pair. A pure argument on zero gives n_u, and on
   a positive stack gives only diagonals. No pure Y can
   be second. At E_j the second product has a nonstack
   operator. At F_i a numerical second argument is either
   zero or comes from y^v x, so the extra spine K(i,t)
   is F_i or has t≥i−1. By the same calculation the only
   F from a mixed tail at F_i has the form F_{i+v−1}
   from (y^v x) y. In particular the index is at most i+R.
   For R>0 every F_i supplies F_{i+R}, even at i=1.
   At the two zeros the chosen subtree evaluates to
   σF_{1+R}, and enclosing products retain the literal.
   The d=2 exception here has R=0.
3. At F₁ use b≤2h+2. Consequently with
   C=4h+7 every positive pair supplied by an E or F
   opening satisfies |2(i−j)−1|≤C, using i,j for the
   resulting pair. This includes all diagonals.

Two consequences replace the old support bound.

* After an input or a K opening, successive projections
  before the next K opening introduce only diagonals. If
  the current value has a positive off-diagonal literal
  with |2(i−j)−1|>C and max(i,j)>m for the input bound m,
  **every off-diagonal literal** in it belongs to that
  pair and its swap. Only case 1 can supply it.
* Starting at any diagonal, every positive literal on
  the successive exposed **left** path satisfies the
  absolute bound C. Indeed at each positive K(i,j) the
  first literal on that path is K(j,i−1), preserving
  the absolute quantity while positive. At every F
  use cases 2 and 3. The left path goes through unary
  names by parameter. Thus it reaches a literal in
  the actual opening before using another K rule.

For example at V₂=x, V₃=x x the layer A*(n₁,r)
on a rigid r contains K(1,1). Hence the opening of
Q₂(r) contains it even for a fresh inert r. The same
literal occurs in the outer H layers of K(i,j) for
every i≥3. This disproves a lower bound on **all**
successors growing with max(i−1,j) for this syntax.

## 3. Local extraction survives the small numerals

Use the left trace of [§2 of the local argument](2026-12-14-sole-uniform-local.md#2-how-many-decreases-can-precede-the-first-literal).
Treat every K as a terminal in a trace through syntax.
An S name contributes one star since its exposed right
child is rigid. The blocks of d observations on a rigid
input are now

    W_t = c_d … c₂ t,
    c_l = t for V_l=x,   u for V_l=X_u and t=0,
          * otherwise.

Only the last t can change to a star on a prefixed
input. In a positive K group the opening gives
W₀ … W_{i−2} then d−2 tail entries and a star, then
K(j,i−1) at di−1. At d=2 even the extra prefix at E₁
still exposes D on the left. At two positive assignments
the d−2 entries are stars or one of i−1,j. At F_i
for i>1 and d≥3, a second run of index i starts at
di−2, by the alternatives for the second product in the
local argument. In particular with X_u as second
argument the value on positive x is a nonstack and
H_i on it still contains the full first i−1 blocks.
At d=2 the first run has index i−1, followed by the
possibly changed block and then the run of index i
at 2i−2, as in [the short proof](2026-12-14-sole-uniform-short.md#2-local-parsing).

In the local language B_m permit in addition single
numerals ≤h. Keep all stars, single numerals ≥m and
complete groups W₀ … W_{t−1} for t≥m with the optional
last change. Require safety at each J(r,n_j) and Q_j(r),
meaning the syntactic left trace of r is in B_j.
At j≤h this holds automatically. Use R_m for safe
nonstacks whose stripped trace belongs to B_m.
A terminal rigid hole or K is a member at every level.

The two closure properties of the local proof hold.
Two members at m multiply within R_m by the new first
induction, as a new S adds a star and imposes no further
condition on its parameter. Multiplication by n_j in
either order preserves R_j. In the left order each
layer at t<j works at level t. The mixed arguments
use the previous stage, a Y on the nonstack uses two
nonstacks or S, and an X on the stack uses a low numeral
at zero or the left order at t on a diagonal with prefixes.
The layer output is safe and the whole sequence of layers
prepends one permitted group. In the right order the
positive stack case uses the left order at j for pure
Y as well as mixed arguments. Ground Y then attaches
to a rigid operator. At zero a pure argument on the stack
again gives a low numeral. The other operations are those
of §1 with the same safety checks. Thus Q on a safe
parameter with the required suffix opens safely. For
Q₀, Z and S use level zero. Safety is hereditary for
subterms and is preserved under projections down to the
first terminal.

Put

    M=4+max(d+2h+2, both input heights),    T=2h+12,
    c=2M+8,     L=c+2,     m=max(b of the inputs),
    a=10(m+h+C+L+T+10),   s=4a.

The first literal of any rigid value projected from an
input in the full system is preceded by at most M safe
pieces. Indeed each source product contributes at most
one safe trace on opaque holes, ending at one of those
holes or at a newly supplied K. This includes arbitrary
subterms by safety. A designated bottom S instead of a
product also contributes one. The inner bodies have
height ≤d+h and the exceptional source height ≤2h+2.
Outer H and possible root compilation each add at most
one. Starting at a unary opening on a parameter in this
base expression adds at most one further piece however
many later openings occur, by safety up to the hole or
a new terminal. A K opening resets the argument.

For an initial positive pair with smaller coordinate
≥a−L−c−1 and absolute coordinate difference ≥C+5,
any matching projected rigid term has first left literal
exactly a pair among its first c groups, at the correct
offset. To see this use [local extraction](2026-12-14-sole-uniform-local.md#3-local-extraction)
and the d=2 modifications just cited.

* Across a large, smaller, large triple the last large
  numeral j and the smaller l−2 are both >h, with j≥l+3.
  After j in one safe trace, l−2 must lie in a complete
  group of height at least j. It cannot be a low entry
  in W₀. The subsequent W_l supplies l before the next
  zero, contrary to the short part of the smaller
  group. Thus the same M disjoint intervals force an
  early literal.
* In the large target groups the only zeros lie in W₀
  and its last symbol is zero. A proposed large run
  therefore aligns just as before. The one-based entry
  di after a shorter positive group is now possibly
  a numeral ≤h at the beginning of W₀. It still differs
  from i−1 for i≥T−2. The contradictions for F or
  second index one use only the two run positions
  already verified.
* In comparing K(e,f), e≥T and f>1, against a target
  group K(i,j), the test just given yields e=i.
  The next groups are K(f,e−1) and K(j,e−1).
  For f>j use the entry dj since j is large. For f<j
  the entry df may agree even at a wrong f. Instead
  the following K(e−1,f−1) starts a run of index
  e−1≥T−1 at offset df−1 strictly inside the j group.
  Alignment forbids this. Thus f=j. This argument also
  applies when shifting a small first index to the
  second position.
* For both indices below T the opening bound is ≤T+h+1,
  also at D. No observation above this limit is possible
  until reaching a larger literal. The initial positive
  groups have both coordinates above T+h+3 throughout
  the local test, so a first such large literal is
  excluded by the same parsing test.

This proof uses the coordinate size of an encountered
literal only through the upper bound on its opening.
A newly introduced small diagonal cannot escape these
tests.

## 4. The positive stop

Require a positive pair of maximum at least s to have
minimum at least a. Stop at K(a,J) with J≥s. Every
input satisfies the restriction, and every projection
before a stop preserves it. Diagonals satisfy it
automatically. For all other literals use §2. If no
mixed tail contains x y, the absolute bound of §2
enlarged to max(C,2m+1) persists at every positive
literal. Thus no stop is reached.

Otherwise compare a reached stop K(a,J) to a different
rigid term t reached up to the stops. Suppose equality
holds in the full system. Local extraction puts the
first literal of t at a later group than the initial
one, since zero offset would give the same root.
The next pair K(J,a−1) is forbidden. All further
pairs among these first c groups have maximum <J,
minimum ≥a−c−1 and difference ≥C+5. Thus all the
off-diagonal support of t belongs to this first literal
and its swap by §2.

In the full system follow L selected x y occurrences
from K(a,J) to K(a−L,J), opening K(v,J) and entering
the copy K(v−1,J) each time. Choose the following route
so that every rigid term visited has first left literal
one of K(J,v−1), K(v−1,J) in the interior of that
opening. Both the stop and the endpoints themselves
have maximum J and the required large difference.

* Go left through the outer H layers, then through
  the spine to the argument with the selection. These
  positions all lead left to K(J,v−1). At a position
  after the second take right into the argument.
  At position two enter its stripped value by taking
  right and d left steps through the one layer wrapped
  around it by the first product's prefix.
* Inside the selected mixed tail every stripped nonleaf
  leads left to one of the two stated pairs. Indeed
  two stacks at a bottom give one of those pairs. At a
  nonstack operator the stripped left child is exposed.
  At a stack operator n_p on a nonstack operand the
  stripped operand is reached by dp left steps. These
  choices enter the selected subtree whenever it is on
  that side. For a selected operand at a nonstack
  operator with q prefixes take right and dq left
  steps, stripping as needed, by §1. These latter
  positions all lead to the operand's first literal.
  Diagonal siblings never need to be entered.

Project the supposed equality along this route. At a
first K on the other side there are two possibilities.

1. An off-diagonal literal has maximum <J and is one
   of the two orders already found. Use this literal
   as target in §3, with the current rigid term on the
   route as the projected counterpart. Its first literal
   would have maximum <J, impossible.
2. For a diagonal, follow left on both sides until
   the route term reaches its first literal. Now use
   **that** unbalanced pair as target in §3. The
   other value is a projection from the diagonal.
   Its first literal would have to be an early positive
   pair of this target, still with absolute quantity
   |2(i−j)−1|>C. This contradicts §2, irrespective
   of the size of the diagonal.

No K can therefore open on the opposing side. At the
endpoint extraction forces an off-diagonal literal
with minimum ≤a−L, impossible since only diagonals
could have been added. The deletion principle now
makes every positive stop inert on the input comparison.

## 5. Restricting the other rules

Choose k=s+2h+10. Bound the F indices by k+R−1.
At R=0 this is closed, using §2, E indices below s
and the fact that unary rules add no F. At R>0 use
[the F-column descent](2026-12-14-sole-uniform.md#5-the-other-two-finite-bounds)
with the positive restriction. The successive sets
place no bound on diagonals or unary labels. At a stage
i≥k the root F_i supplies F_{i+R}, all in the next
set by §2. A route to that literal through syntax
uses no other K root. A finite proof ceiling and
downward induction therefore allow deletion of
F_k through F_{k+R−1}. The ceiling is used only in
the proof.

Now require b≤b₀=k+R+2h+3. This includes both inputs.
Along projections §2 preserves it. In particular
positive openings with both assignments positive have
b≤max(B,h), E and F use the fixed thresholds, and
every Q_j with j≤b₀ introduces diagonals only through j.
We can retain just the K and Q rules on these ranges,
keeping the previous stops inert. Deleting all others
is harmless by common-reduct induction since they
cannot be reached. This gives finitely many K and Q
templates.

Put H=d+h+2. In a Q rule no new Z index exceeds H.
For a mixed product n_t · b on a nonstack of at most
one prefix, use induction on t. At t>1 the nonstack
parts at positive stack t−1 have at most one prefix.
The pure stack comb begins with one prefix on K and
uses the same induction for any further products.
At t=1 left zero applications can add a prefix per
level. Throughout A*(n₀,b) there are at most h+1 such
prefixes on any operand, and the pure X stacks append
to a rigid operator. The right zero calls therefore
satisfy the bound. Apply this in A*(r,n_j) on a
rigid parameter. The positive case uses the one-prefix
bound and the pure Y case starts with σK(j,j). At
zero use the same height bound directly. In all cases
the new S rules create no Z.

In Z_m(z) take x=σ^m z,y=n₀ in the innermost layer.
In mixed tails the only stacks are the y leaves.
Prefixes are bounded by h except on y^u x. Thus
right zero calls produce positive Z through max(H,m+R).
A pure X uses two nonstacks only, and a pure Y gives
a stack appended to a rigid operator. The second
product is the one analyzed in [§5 of the local proof](2026-12-14-sole-uniform-local.md#5-unary-openings-when-v₂-is-large).
The preceding layers on two nonstacks introduce no Z.
At R=0 the Z indices are therefore bounded by the
maximum of H and the input and retained K indices
of that name.

### The case R>0

Every nonstack in the retained alphabet reaches a
stopped K. Strip prefixes, go left to a literal and
unless stopped continue through positive pairs with
decreasing sum. From any F use the selected F jumps
until the stopped interval. The shortest distance
to a stop by child choices and stripping prefixes is
finite and preserved by equality. Count one per step.

It would be unjustified to add this distance through
an arbitrary Q context. Instead use only contexts
built with stacks, J, prefixes, Z, Q₀, S and one rigid
hole z, without literal K. By §1 the corresponding
unary templates stay in this syntax. Every route
to a stop from a nonstack context on r must enter
a copy of r. Consequently any proper rigid such
context on r has strictly greater distance than r.
Thus [the length and offset lemmas](../paper/length.tex)
hold on these contexts by left projection. All
contexts in the path test below are of this kind,
even though r itself is arbitrary in the retained
alphabet.

Take k₀ greater than the largest Z index of the
inputs or retained K definitions and at least
10H. Mark Z indices k₀ through k₀+R−1. At a
stage m≥k₀ bound Z indices by m+R−1 and allow
**every** S. The right length at Z_m is
d(m+1)−1 by §1 and the second product, as before.
For the path to Z_{m+R} use a selected occurrence in
a mixed argument. Here are the checks for using
Appendices B and C of the length argument.

* In the innermost layer a pure Y gives a stack,
  ruling out a match to a positive Z at the J
  where it is appended. A pure X has stripped
  length ≤h, by the two-nonstack formula. In
  every outer layer both pure forms have stripped
  length at most h plus the greater input length.
  In the pure Y case at a prefixed input S_q has
  length one more than its parameter, just as a
  product would. A layer adds d to stripped
  operand length. Thus the same outer-layer gaps
  and second-product calculation apply.
* The selection lies in a mixed tail. Follow the
  route there, using the extra d(m+1) left choices
  for a selection in V₂ as in the local proof.
  In the tail and in every auxiliary layer around
  a selected operand, the formula in §1 applies.
  The later arguments in such a layer have lengths
  ≤h+max(a,ℓ(w)) for operand length a and
  stripped operator w of length ≤h. The first
  product adds at most dh to its right length
  when the operand has prefixes, since an operand
  containing the selection has at most h.
  Intervening gaps are at most (d+2)h except
  at the permitted returns with left child z.
  In particular d(m+1)−1 is larger. No S root
  is visited on the route. A designated pure Y
  is never selected, and inside the layers one
  goes left through their spine. The other unary
  roots on the route have index below m.
* Hence every intermediate match to Z_m must
  give the same parameter up to equality by left
  projection. A proof ceiling on Z and downward
  induction now work as in Appendix C. K and Q
  obey the bounds above, all S rules are allowed
  and add no Z, and each intermediate term fits
  the next stage. The endpoint Z_{m+R} lies
  outside the current stage.

This separates each marked root among the allowed
terms, with equal parameters necessary for a match.
Make the marked symbols free. Indeed in common-reduct
induction a matching marked pair reduces to the
parameter comparison. If the reduct retains the
name take its parameter, otherwise take the exposed
left child of the J reduct. Either supplies a proper
subterm reduct. All other root cases are unchanged.
This proves preservation on the reached set, also
allowing the parameter step at a free name.

### Final finite comparison

Keep the finite Z range just proved, with free marks
when needed. Compute all retained active K, Q and Z
templates. Take the maximum S index there and in
the inputs, or zero. By §1 an S opening introduces
no higher S index and no K, Q or Z. Thus this
bound closes the remaining alphabet. In particular
there is no need to bound S by the actual Z rise.

The finite rules meet the principal-path hypothesis
of [the finite comparison with ground siblings](2026-12-14-sole-uniform-frames.md)
by §1. Its effective automaton construction decides
equality, and all restrictions preserved the two
input answers. This completes the ordinary argument
on the stated grammar. Arbitrary nested squares,
a pure nonleaf Y at the second position and other
head forms are outside this proof. The general
[one-letter question](../research/questions/Q005.md)
is open.
