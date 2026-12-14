# A stack seen away from the left path

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [route](2026-12-14-sole-uniform-hidden-route.md) · ordinary argument for review

Use the [mixed argument](2026-12-14-sole-uniform-mixed.md),
including its notation. Here d≥2, V₁ is a nonleaf, A contains
neither x x nor y y, and **both** x y and y x occur. Require
R>0. We aim to remove the positive tie exception.

In this note use the full equations until deleting a set of
positive K rules. Observe rigid values by going left at
exposed J's. We use *equality* at each position, which compares
the rest of both terms too. A trace of stack indices only at
the immediate right children would lose information.

## 1. A monoid of formal contexts

Take one rigid hole z, with no literal K in a context. In formal
comparison z is a new inert constant. Keep every unary rule.
Use L for taking an exposed left child. Length ℓ is the number
of L steps to z in a rigid context. Take the stripped value for
a prefixed nonstack. As before this is syntactic descent at J
and through the parameter of each unary name. It adds under
composition and is invariant under formal equality by projection.

**Cancellation.** With any rigid ground r, equality of two
contexts applied to r is formal equality. Indeed r reaches
arbitrarily many different K. Go to its first literal, then
use y x as in §4 of the mixed argument, continuing by the F
jumps. If r≈C[r] for a proper rigid C, choose one such K whose
rule is unused in the finite equality proof. Omit just its
rule. The first visit on a path to it still works, and shortest
distance by projections and prefix stripping to that inert K
is finite and invariant under the remaining equations. From
C[r] any such path must first enter a copy of r, which takes
at least one step, a contradiction. Now use the common-reduct
induction of [§3 of the finite comparison](2026-12-14-sole-uniform-finite.md#3-removing-a-parameter).
The same cancellation holds over a formal rigid argument on
z, since ℓ alone excludes a proper fixed point. Substitution
gives the reverse implication in both cases.

If C[r]≈D[v] and ℓ(C)=n≤ℓ(D), left projection gives
r≈T[v] with T=LⁿD. Hence C∘T≈D formally by cancellation.
In particular the monoid of rigid formal contexts modulo
equality has unique factorization into indecomposable factors.
Existence follows by splitting proper factors of positive
length. For uniqueness compare first factors of two products
and apply the preceding test, with the remaining products
as the two formal arguments. The shorter first factor divides
the longer on the left. Indecomposability gives equality
of those factors and then of the suffixes.

For a formal value let μ be the maximum of zero and all stack
and Q indices. An opening does not increase μ by the mixed
bounds. In a Q_j opening the index j survives, since x y in A
gives J(r,n_j) on its rigid parameter r, retained in the
result. In particular it retains a literal stack, even when
enclosing products strip prefixes. All unary rules retain
the parameter. Thus μ is invariant, and composition takes
the maximum. Encode a rigid context by replacing each
indecomposable factor by ℓ of that factor many copies of
its μ. In the comparison above the code of C is a prefix
of that of D. No algorithm to find these factors is used.

## 2. Alignment

Write W_t^p=A(n_t,σᵖz), W_t=W_t^0. Each is rigid of length d.
Indeed V₁ on this assignment is a nonstack, so the first
product has stripped left child z. Later products append J.
A run D_i consists of W₀,…,W_{i−1}, outermost first, on a
rigid base. The last block may be W_{i−1}^p for any p.
In particular H_i on a nonstack supplies this run.

Each block has μ=t. For t>0 use the occurrence y x.
The product (σᵖz) · n_t keeps t, directly for p≤1, and
otherwise because x y inside A(σ^{p−1}z,n_t) supplies the
same contact at lower prefix count. All these nonstack
subvalues are retained in the enclosing products after
possibly stripping prefixes. Concretely, on two nonstacks
the stripped operator occurs on the left and the stripped
operand occurs by going right and following the d-step
layers. At a left stack the H layers retain the stripped
operand, and at a right stack the stripped operator is
retained. This argument also applies to any nonstack
subtree evaluated in A.

Each nonempty residual L^a W_t^p for 0≤a<d has μ≥t−1 for
t>0. The first product still contains stripped V₁ evaluated
at the two inputs. A y x bottom gives t as above. An x y
bottom gives σH_t(σᵖz) containing W_{t−1}^p with its base
substituted. This proves the residual bound.

**Alignment lemma.** In a comparison, two runs of at least
three blocks which overlap in even one left step must start
together. Suppose the later run starts u>0 steps after the
earlier, inside that run. Project the earlier value by u,
treating the possible residual of a block as a new factor
before factoring into indecomposables. Compare the resulting
prefix codes by §1.

* At u≥2d the first residual has positive μ and length at
  most d. Its code cannot be a prefix of W₀, of μ=0.
* At d≤u<2d the next entire block W₂, possibly changed at
  the end of the run, has μ=2 and ends within 2d steps.
  The other side has μ≤1 through its first two blocks.
* At 0<u<d both first blocks have μ=0 on the compared
  portion and the two copies of W₁ are ordinary. The
  first tag 1 of W₁ occurs u steps earlier on one side,
  a contradiction.

Only the earlier starting portion through the indicated
blocks and the first two ordinary blocks on the later side
are used. This does not assert equal run lengths for
arbitrary bases.

## 3. How early can an intermediate stack appear?

For a formal nonstack T and integer t>0, let δ_t(T) be
shortest distance to the stack n_t by either exposed child.
Give nonstack prefix stripping cost zero. An absent target
has distance ∞. The inert z has distance ∞. Stacks are
terminal, so δ_t(n_l) is zero for l=t and ∞ otherwise. By projection these distances are invariant
under formal equality. Set

    e_t = δ_t(W_t).

This number is finite by the literal J(z,n_t) from y x,
since one can enter any stripped nonstack subvalue as in §2.
We need

    δ_t(W_t^p) ≥ e_t     for all p≥0.                   (1)

We give the cost details to allow for deep occurrences.
In a fixed context with one or several rigid holes, shortest
distance after substitution is the minimum of its own distance
with holes inert and the distances to the holes plus their
substituted distances. This follows by first entry, since
unary opening commutes with substitution. In particular
monotonicity holds for products on opaque inputs of fixed
prefix counts. A two-nonstack product has distance at least
one plus the minimum of the two input distances. It introduces
no stack or name and the first choice costs one. If the
operator is rigid this is equality.

In fact a two-nonstack product has nondecreasing distance
when **both** stripped distances and both prefix counts
weakly increase. Induct on the sum of the larger counts.
For an originally rigid operator use the direct minimum
and the new lower bound. Otherwise both products use
(σa) · v = a · A(a,v). Compare the evaluations in A by
tree induction. Every product uses strictly smaller total
count on the new side, since a has lost a prefix, all
nonleaf products are rigid, and a pair of leaves uses
distinct variables. Thus the distances in A cannot
decrease. The outputs are rigid, so the last products
by a also use the induction hypothesis.

Now fix the target t. For 0≤l≤t compare the calculation on
x=n_l,y=z with that on x=n_l,y=σᵖz. Prove nondecrease of
distance for every subtree, also allowing z to be replaced
on the two sides by arbitrary rigid inputs with nondecreasing
distances. The leaf x is the only stack. Induct on l, then
up the tree.

* At l=0 a left stack only adds a prefix. Nonstack operators
  can gain a different prefix count only at y or a chain
  x^a y, whose stripped value is the input rigid argument.
  A product with such an operator has distance exactly
  one plus that argument's distance. Its left child gives
  the upper bound, and all other paths to n_t must also
  enter that argument since no positive index is created.
  More generally the prefix counts are nondecreasing
  throughout, since a left zero stack adds one and all
  other products are rigid. Thus all two-nonstack cases
  follow from the strengthened bound, including when a
  prefixed operand gains further prefixes. At a right
  zero stack the left child always exposes the stripped
  operator and no positive index is created. This proves
  the base case.
* For l>0 each nonleaf has one prefix when its operator is
  the leaf x, and zero otherwise. In a left-stack product
  use the induction at l−1,…,0 on the H layers. If the
  operand has the same prefixed form on both sides, fixed
  context monotonicity suffices. Only the leaf y can gain
  prefixes, and then only the first layer needs the
  induction comparing different counts.
* At a right stack, unchanged operator prefix counts give
  fixed context monotonicity. A change occurs only at the
  leaf y. At l=t the original right child n_t gives distance
  one, already minimal. At l<t the mixed product creates no
  t and exposes the stripped operator on the left. Both
  distances are one plus the corresponding input distance.
* At two nonstacks use the strengthened bound. All
  nonleaf prefix counts agree and the count at y can
  only increase.

This proves (1), using the same inert hole on both sides
at l=t.

## 4. Allowed sections of a left path

Define classes B_m of formal nonstack expressions by the
following rules. All memberships are for the given syntax,
before passing to equality. Letters r denote rigid inputs,
v nonstacks.

* The hole is allowed at every m. Add or remove nonstack
  prefixes freely.
* Form J(r,v) from two members at m. Also form J(r,n₀),
  Q₀(r) and Z_k(r) from r at m.
* For i≥m and i>0 form J(r,n_i) or Q_i(r) from r at i,
  and H_i(v) from v at i. In this rule H_i denotes the
  actual computed expression.

Use the least classes satisfying the rules. Equivalently
allow arbitrary prefixes on each rigid output, with no
separate inference for stripping. Membership at m implies
membership at every lower index.

Products of two members of B_m stay there by the two-nonstack
induction. All new nodes are J with nonstack children. Both
mixed products with n_m stay in B_m. Use H_m for a positive
left stack and the direct cases at zero. With a right stack
use the direct cases or A(a,n_m) as in §1 of the mixed
argument, with induction on operator prefix count. Every
nonleaf lies in B_m. Consequently

    C_i=v∈B_i,      C_s=A(n_s,C_{s+1})∈B_s     (s<i)

at the successive layers of an allowed H_i. An allowed
Q_i at i opens within B_i. A Q₀ or Z on a member at m
opens within B_m, since the product calculations use only
nonstacks and the stack zero, allowed at every m.

**Safety.** Every exposed child of a member of B₀, if
nonstack, is in B₀. Moreover at a contact J(b,n_j) with
j>0 reached by projections before the hole, b belongs
to B_j. To check this directly, an H_i in B₀ has outermost
layer A(n₀,C₁). Use the last display to form this layer
in B₀. Its first product on two nonstacks is a J formed
by the ordinary J rule. Each further operand is a member
of B₀ or n₀. Thus for this root the H_i membership can
always be replaced by an explicit J construction. At any
other J the assertions follow from the formation rules.
Unary openings stay in B₀ as just proved. This proves
safety for arbitrarily many projections.

**Delay.** For t>0 and j>t every member U of B_j satisfies

    δ_t(U)>e_t.                                            (2)

Suppose otherwise and choose such a counterexample over
all j>t of smallest distance. Strip its prefixes. The
hole is impossible. At an ordinary J the next nonstack
is still in some B_l with l>t, and a stack argument is
never n_t. At a unary name both exposed nonstack children
remain at some such level, since at positive Q_i we can
work at i. They yield a shorter counterexample if the
target is reachable within the claimed distance.

For H_i(v) with i≥j the outer t layers have indices
0,…,t−1. None can supply n_t on its own, including by
unary openings, by the mixed bounds. Any path to that
stack has to enter the next layer, costing at least one
per layer. At layer t, reaching the target before entering
the next operand costs at least e_t by (1). If instead
the path enters the stripped next operand, that operand
belongs to B_{t+1}, including when it is stripped v.
It would give a shorter counterexample. This proves (2).

In particular if a term C[r] for rigid C∈B_j equals a
term beginning with W_t for 0<t<j and ℓ(C)≥d, there
is a contradiction. By §1 the formal context C must be
W_t composed with its d-th left derivative, modulo formal
equality. A path of cost e_t to the stack in W_t with
inert hole still works with this substitution. This
violates (2).

Following L through any member of B_j we thus have two
kinds of positions. Either we still have a member of B_j,
or we entered a complete run D_i, i≥j, by the H_i rule.
On leaving such a run the stripped operand is again in
B_j. Indeed every other constructor stays at level j
on the left. Inside a run no such assertion is required.

## 5. A bound before the first literal

In either input tree or in A evaluated on stacks, a left
path down a rigid subvalue to its first literal splits into
a bounded number of pieces. A piece is one
arbitrary step or a section C[r] leading in ℓ(C) left steps
to r, for a formal rigid C in B₀. This is a bound on the
number of pieces, not their lengths.

Here are the details. A product of stacks contributes no
steps before a literal. At a mixed product regard the
stripped nonstack as an opaque hole. Even with its original
prefixes restored it belongs to every B_j, so the result is
in B₀ and gives one section. All its nonstack subcontexts
are in B₀ by safety and the left-parameter property. At
a product of two nonstacks keep two different opaque rigid
holes. The resulting syntax on those holes contains only
J and prefixes. There can be more than one such step on a
path in a subterm. Count each separately as follows.

Let N be the maximum of the two input heights and 2H+2.
This includes the source A(n_t,V₂(n₀,n₀)) at the exception
before the outer H_t. In a tree of stacks of height ≤N every
nonstack result has at most N+1 prefixes, by height induction.
A product can add one to its right input at n₀ or supply up
to two directly. On two nonstacks enumerate pairs of prefix
counts up to N+1 on two rigid holes. Compute the maximum B
of one and all lengths of left paths in the resulting finite
syntax down to either hole, including paths starting in
subterms. Products are total and independent of the rigid
interiors. Thus BN pieces suffice by height induction, also
for all subterms.

An outer H layer sequence in a K rule adds at most one
section, by the H_i rule on the prefixed opaque hole.
Compiling a unary root adds at most one more. On projections
since the input or last K opening there is at most one
additional section. Indeed at a unary name with parameter
in the base expression start a B₀ context on that parameter
as a hole. Further projections remain in B₀ until the hole
is entered. A new K is always opened at the entire current
root. Thus we may take

    M = BN+3

for all projected rigid terms, even if the projections
continue past any proposed stops.

**Forbidden interval.** Consider a target containing three
consecutive long runs, first of size h, next of size l and
then another long run, with h≥l+3. Here size is the number
of blocks. The runs can be separated by gaps. Consider the
interval of steps starting with ordinary W_{h−2} in the
first and ending after W₀ of the third. Suppose both values
are equal and the opposite side traverses a single B₀
section throughout this interval.

At W_j with j=h−2 use the ordinary y x bottom to project
to J(b,n_j), where b is the rigid argument under that block.
The path to this J does not enter b. In fact it works with
an inert hole there. On the opposite side let the remaining
formal section at the block start be C, with at least d
steps. By §1 it equals W_j composed with LᵈC, formally.
In this formal comparison the projection to J therefore
works from C, and the resulting left child b′ belongs to
B_j by safety. The inert hole cannot be entered before
reaching J. We have b′≈LᵈC formally by projection, so
their lengths agree. Substitute the original ground base
for the hole. We can use this B_j section throughout the
rest of the interval.

At ordinary W₁ of the second run (of at least three blocks)
there are still at least d steps. By (2) the opposing
position cannot be at level B_j. Thus it is inside a
complete run D_i with i≥j. By alignment its start must be
that of the second run. Since j>l, the run is longer.
If its end comes before the third run, further information
about the gap is needed. In particular, with gaps bounded
by H it suffices to require

    h ≥ l+H+5.

Then the opposing run overlaps the third run and alignment
is impossible. We use this stronger margin throughout.

Consequently M disjoint intervals of this kind force a
first literal by the end of the last interval. Each contains
more than one step and would otherwise require a distinct
boundary between pieces.

## 6. The groups of a positive literal

Write the two stack assignments at K(i,j) as a=i−1, b=j.
At a,b>0 the left path to the next literal contains a
fixed list of runs with sizes drawn from a,b. Each size
is followed by a fixed gap of single steps, possibly zero.
Denote the list by labels X,Y according to the selected
coordinate. There are n≤H+2 runs, starting X,Y. Write g_k
for the gap after the k-th run, starting at k=0. The total
gap is at most H. The following construction also gives
the next literal.

* H_a supplies D_a. The first product in A is n_b · v with
  v=V₁(n_a,n_b) a nonstack. Thus after d−1 steps through
  the other products we reach H_b(v), supplying D_b.
* Continue on stripped v. At a left leaf on a nonleaf
  operand append a run of that leaf's index, and continue
  inside the operand. At a nonleaf on the left use one
  step and continue there. At a bottom pair x y stop at
  K(a,b). At y x stop at K(b,a). All nonleaves on these
  positive stacks are nonstacks, so these tests are
  syntactic.

Thus the next assignments are respectively

    (a−1,b)     or     (b−1,a).

Call these the fixed and swapping cases. All run sizes
here are counted in blocks. Distance in steps between two
consecutive starts is d times the run size plus its gap.
The last block may change as allowed in §2. The repeated
group structure holds as long as both assignments stay
positive.

Choose

    T=100(H+10),    G=T⁴,    c=2M+20.

Consider a target K whose initial stack assignments have
minimum and absolute difference both ≥2G+2c+10. For the
first c+5 groups the minimum and difference exceed G.
Every group contains both a large and a smaller run, their
order depending on the assignments. Within every pair of
consecutive groups there is an adjacent drop from a large
run to a smaller run. If neither group has an internal
drop, the first ends large and the next begins smaller.
Use the following long run too, possibly in the next group.

**Early literal.** Compare the target to a rigid term
reached by projections from either input. Its first left
literal is reached in the initial groups. Indeed select
one drop in each of M consecutive pairs of groups, starting
at group zero. The drop size exceeds H+5. Use the intervals
of §5 ending after W₀ of the following run. They are
disjoint. Even if one ends at the first block of the run
where the next one starts, the latter starts only at its
penultimate block. §5 forces the literal by group 2M.
There is room for the next local tests inside c+5 groups.

Here is a useful consequence of alignment. While comparing
two strings of long runs, if gaps on either side are
shorter than a run on the other, their starts match
consecutively after a common start. A run cannot overlap
a second run on the other side. Nor can it fit inside a
gap. Equivalently for two proposed next starts the earlier
would lie in the preceding run or in a gap and extend
into the other next run. Both violate alignment. This
argument is local. To align a first start on one side
inside the other string, use the current run there or
the one just after its gap. We use this only with at
least one spare run on both sides.

## 7. Excluding a small coordinate

Let P be the larger target assignment in the group where
the opposing first literal is reached, and put a′=e−1, b′=f
for that literal K(e,f). First

    max(e,f)>P/10.                                        (3)

To see this, project from the point of encounter to an
ordinary W_t at t=⌊P/2⌋ in a large run of the next group.
There the occurrence y x allows a path to n_t. The whole
path costs at most 10(H+2)²P, counting nonstack prefix
stripping at zero. Each group has at most H+2 runs of
size ≤P and at most H other steps. Inside W_t each
ancestor of y x costs at most d(t+1)+1 to enter the
selected stripped nonstack subvalue. A left stack uses
dt left steps, a right stack one, and two nonstacks one
or at most d+1 by the product formula, since nonleaf
results have at most one prefix at positive t. There are
at most H such applications including the last choice
of the stack.

On the other hand starting from a literal of size ≤P/10
requires more steps. Use size max(i,j) here. To reach
n_t there must be a visited K of size at least t−H−2,
by the bounds in §2 of the mixed argument and the fact
that unary openings do not increase b of a value. For
the list of successive visited K, a strict increase of
the running maximum above P/4 can be at most H+1 and
comes only from F_i or E_j, with source of size ≥P/5.
An opening at the small exception cannot do this.
Before the first size at least t−H−2 there must thus be
at least P/(10(H+1)) such record increases, counting
the one attaining the threshold. The available increase
t−H−2−P/4 exceeds P/10.

At an F_i of that size the H_{i−1} layers cost at least
i−1 before entering **any** next literal. Each layer on
the preceding nonstack contains no other literal and
costs at least one before entry. At an E_j the next
literal has first coordinate at least j by the X shift,
so charge the corresponding cost at that next opening
instead, omitting the very last increase if necessary.
Each segment between literals is charged at most twice
and each charge is at least P/6. The total exceeds
P²/(1000(H+1)), greater than the target cost since
P>G. Equality transports the target path, proving (3).

Suppose min(a′,b′)<T. Put U=max(a′,b′) and q=3(H+4).
In the first q groups from that literal the only possible
run sizes, apart from small sizes ≤2T², are within 2T²
of U. Here are details including the exceptions.

* As long as both assignments are positive use §6. At a
  zero assignment the other is still large. Every numerical
  subvalue of A is zero or within H above that other
  assignment, since a numerical application has a chain
  of zero operators ending at the positive leaf. The
  next K is a record with positive first coordinate at
  least the large assignment. Its second coordinate is
  zero or also large. Thus each coordinate that stays
  large changes from some preceding large coordinate by
  at most H+1 per group, and a small coordinate either
  remains small or becomes large. The large one persists.
  The exceptional D cannot occur. The bounds hold since
  T+(q+1)(H+1)<2T² and U>P/10−1.
* Even at zero, left descent through a numerical tree to
  the first literal uses at most H single steps and H
  runs besides the outer H_{i−1}. On a nonstack product
  follow the stripped operator if nonstack, costing one
  step. Otherwise a stack on a nonstack adds a run with
  the stack index, possibly zero. Two stacks giving a
  nonstack supply the literal itself. Inlining a unary
  root does not change this count.
* Every group has a large run except possibly at E_j,
  which has one in the very next group. Indeed a large
  first assignment gives the outer run, and for two
  positive assignments §6 includes both. At E_j the
  next first assignment is at least j−1.

Ignore small runs, counting them as gaps. The intervening
gaps between large runs, including any initial delay, are
at most 3(H+2)(2dT²+H+1)<G/10. This uses d≤H.
Each large run has more steps than a target gap, and
each target run has more steps than these enlarged gaps.
The first large start and the next n+1 large starts must
therefore agree with consecutive target starts by §2
and §6. There are enough starts in q groups since at
most every other group lacks a large run.

The n+1 target intervals include the first two intervals
of some group. This uses at most three more target groups,
even if n is small compared with H. They differ in length by at
least dG−H. The corresponding intervals on the literal side
differ by at most 4dT²+G/10, a contradiction. Thus a′ and
b′ are both at least T.

## 8. Identifying the start of a group

The literal now starts with at least three complete
positive groups with run sizes ≥T−3. Thus its start is
a run start on the target side, and the next 2n intervals
agree by alignment in both directions. In fact an extra
group is available on each side. Suppose the literal
starts at position r in the list of runs of a target
group, 0≤r<n. Write (a,b) for the assignments at that
target group, (a′,b′) for the opposing assignments.

In the swapping case the sum of interval lengths in two
groups from phase zero is

    d[n(a+b)−number of X slots] + 2 sum g_k.

Starting r slots later subtracts dr, since after two
groups each size drops by one. Equality to the sum from
the opposing literal therefore forces

    n[(a+b)−(a′+b′)] = r.

Hence r=0. In the fixed case compare each of the first
n intervals to the one n later. The drop is d exactly
at X slots, and zero at Y slots. So the rotation by r
preserves the X slots. On the rotation cycle of slot
zero all slots are X. For each slot k of that cycle put
p=(k+r) mod n. Equality of the intervals gives

    d a′ + g_k = d(a−⌊(k+r)/n⌋) + g_p.

The gap sums cancel on summing around the cycle. Since
k+r=p+n⌊(k+r)/n⌋, the mean of the floors on the cycle
is r/n. Thus a−a′=r/n and again r=0.

At phase zero the first two interval lengths give both
coordinates because their labels are X,Y. We have proved
**local extraction**. Against a target as in §6, any equal
rigid value reached by projection has first left literal
exactly the pair at a group start among groups 0,…,2M,
at the correct offset. No constraint on the subsequent
infinite sequence of F or E openings is needed.

## 9. Positive restriction and decision

Take m to be the largest b of the two input values and put

    l=c+2,    a=100(G+c+m+H+1),    s=4a.

Here a denotes a cutoff on the K coordinate itself. Use
the [positive restriction](2026-12-14-sole-uniform.md#4-stop-before-reaching-large-e).
For a positive K(i,j) with max(i,j)≥s require min(i,j)≥a.
Stop at K(a,J) for J≥s. F indices are unrestricted so far.
These conditions hold initially and persist until a stop.
Indeed E and F can introduce large positive pairs only
with both indices within H of the corresponding positive
assignment. The exceptional D is small. The other K rules
replace i,j by i−1,j in either order. These statements use
the whole-tree records, and unary rules add no K.

Compare a reached stop K(a,J) to a different rigid t reached
before or at these stops. If equal in the full system, §8
puts the first literal of t at a later group of K(a,J).
The zeroth group would give t itself literally K(a,J), since
any other rigid root takes at least one step to a literal.

In the fixed case the later groups have second coordinate
J and first coordinate below a, impossible. In the swapping
case the first later group K(J,a−1) is forbidden. Every
subsequent group under consideration has maximum <J and
minimum at least a−c−1. The large difference and size
force the whole support of t to lie in this pair and its
swap. Indeed the input bound is too small and unary
openings cannot add support. By §2 of the mixed argument
the most recent K opened must have had two positive
assignments. It supplies at most the pair and its swap.

Use x y to follow l copies from K(a,J) to K(a−l,J)
in the full system, as in
[the local proof](2026-12-14-sole-uniform-local.md#4-using-both-directions-of-extraction).
All intervening rigid positions have first literal of
maximum J since both coordinates of a source assignment
are positive. The other side cannot open a K. At its
first such attempt use that opposing literal as **target**
in §8, comparing with the rigid position on the path.
All assignments have the required margins. Subsequent
positive groups of the target cannot increase its maximum,
which is strictly less than J. Extraction would force the
first literal on the path to have that smaller maximum
or less. Thus no K opens there. At the endpoint this leaves
the original support bound on the opposing side, but §8
in the original direction forces minimum at most a−l. This
contradicts l=c+2.

By the deletion principle all positive stops can now be
made inert for the input comparison. Use the F-column
argument of [§5 of the positive cut](2026-12-14-sole-uniform.md#5-the-other-two-finite-bounds)
with k=s+2H+10. Indeed E indices are now below s and give
F indices below k, the exceptional D is covered, and the
true F rise is R by the whole-tree records. At F_i for
i≥k there is a direct jump to F_{i+R}. This gives the
second deletion and a bound k+R+2H+2 on positive sizes.
The support and unary bounds of the mixed argument now
supply [§4 there](2026-12-14-sole-uniform-mixed.md#4-unary-indices-and-decision)
including access to inert constants. This finishes the
ordinary uniform decision on the stated family, subject
to the earlier lemmas. In particular the positive tie
of the mixed argument is covered. The general
[single-letter question](../research/questions/Q005.md)
remains open.
