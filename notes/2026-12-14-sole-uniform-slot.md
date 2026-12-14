# Which slot can carry the target?

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-slot-route.md) · [abstract Lean argument](SoleUniformSlot.lean)

In a positive tie one can sometimes decide
both words by checking **where the other
row would turn right**. In particular this
settles the remaining examples of the
[two-part test](2026-12-14-sole-uniform-slices.md#6-scope-and-a-remaining-obstruction)
and the [failure of finite cancellation](2026-12-14-sole-uniform-cancel.md).
The decision is uniform and includes divergent
inputs. We prove a sufficient condition only.

Use the same P x y=x (y x V₂ … V_d), d≥3,
and arbitrary V. Use the two-square
[numerical test](2026-12-14-sole-uniform-both.md#3-numerical-test-for-both-columns).
Write

    R>0,    A₀=C+G−R>0,    j=i+R−C,
    u=i+R=j+C,             v=i+G=j+A₀.

Use all marks X and Y of
[§1 of the two-part test](2026-12-14-sole-uniform-slices.md#1-a-test-directly-on-the-letter).
A mark X records (u,0). A mark Y records
(v+1,t) or (t,v) with 1≤t≤h. Test the marks
on the E assignment (0,j) and F assignment
(i−1,0). All numbers are as in that proof.
An argument **carries** c when its syntax
contains a mark of type c in the specified row.

## 1. Two sufficient tests

Pass the E and F rows independently.
For either row one can use any earlier
sufficient test there, including the one
using a part with only one kind of mark.
Here are additional choices. Use the
[turn table](2026-12-14-sole-uniform-turns.md#1-left-paths-in-a-single-v)
on subtrees of V. In particular μ is
the distance to a first start in a star
value, possibly infinite. Use the same
large baseline on i as in the two-part
test. The tests only use constants or
comparisons of expressions with a common
linear part in i.

### F row

Select a Y mark, or when C>0 allow X too.
Write c for the selected kind. A Y mark
on the spine at the second product passes
immediately. Otherwise the mark is in a V_f.

Trace the path within that V_f toward the
mark and keep l as in the turn test.
It bounds the preceding consecutive left
choices, capped at d−1. Start it at d−1
for f=2,3 and at zero for f≥4.

* Toward an operator, add one up to the cap.
* Toward the operand of a numerical operator
  leave l unchanged at zero **operator value**,
  otherwise set l=d−1.
* Toward the operand of a star operator w,
  read the answer for w in the F row.
  Test for rejection as below. Afterwards
  set l to zero if w is unprefixed in both
  applications, otherwise d−1.

Reject this choice only at a tested w with
answer (g,type) meeting **all three** conditions.

1. The type is K(j,0), or j=i and the type
   is H(i−1,b) with μ(b)=d−2.
2. We have 0≤s=d−2−g≤l.
3. In the **E** row V_{g+2} carries c.

Thus any Y reached inside its slot without
taking the operand of a star operator passes.
There is no terminal length test on Y.

### E row

At C=0 pass by the initial y x. Otherwise
select either mark inside a V_e and call
its kind c. In this row test only choices
toward an operand b of a high numerical
operator N on the route inside V_e.
For each such choice consider

    μ(b) = m = d(i−N)−2.

If this equality fails there is no rejection
there. If it holds then N≤i−1. Also skip
this choice of operator if b is prefixed
in **both** applications. Prefix counts are
given by the rule in §2 of the turn test.
We use "skip" only for excluding that one
competing position on the selected route.

For the remaining candidates start from b.
Count s left steps along the selected route,
initially zero. Stop at s=m if reached.
Stepping to an operator costs one. Going
into the operand of a low numerical t costs
dt, including zero. Stop at m even if this
interrupts those steps. Before m, on going
to the operand of a star operator use the
right-turn test below and stop. If the
selected mark or an operand choice at
another high operator arrives before m,
reject the selection conservatively.

Put a=d(i−1−N), so m=a+d−2. Test each
candidate as follows. The indicated marks
are now computed in the **F** row.

| Stop | Reject the selection at this candidate if |
|---|---|
| s=m | (y x) V₂ carries c |
| right at s<a | s mod d is different from d−1 |
| right at a≤s<m | the part for f=d−(s−a) carries c |

Here the part for f≥4 is V_f alone.
For f=3 it is ((y x) V₂) V₃.
Pass the E row if some selection avoids
rejection everywhere. In particular for
j≥i the distance test alone always passes.

The tests take a union of the possible
obstructions on the ground and in the unary
application. One could use the same proof
to choose the mark separately in each
application, using the corresponding prefix
counts and entrances.

## 2. Transport from the other row

Use [both intermediate sets](2026-12-14-sole-uniform-slices.md#2-separating-against-two-intermediate-sets)
at a proof ceiling. Write T for the basic
set, W for the next set, D_c for the side
set **omitting c**. Here c denotes also
the actual later symbol at the mark.
Assume separation of later symbols at
their stages. Lower or unassigned roots
are called low. Low steps preserve T
and each D_c. Low and current steps
preserve W. The two current roots are
distinct even on arbitrary arguments in W.

Take a chosen path from a current instance
in T to a missing target c, all proper
intermediate roots low. Use directions L
and Rt to exposed children, stripping on
a right choice when needed. One may group
the right choice and stripping as a single
direction on nonstack right children.
This preserves all the closure and equality
properties. A surviving endpoint must have
the target root. Suppose all matches to
current roots at proper positions, even
in W, give the original parameter up to
ceiling equality when parameters are used.

**Lemma.** If the starting instance has
a low representative in T, there is a
proper intermediate position equal to the
opposite current symbol on the original
parameter. Starting at that opposite symbol
the **exact remaining directions** are
possible and reach c. Every position after
leaving this opposite symbol stays in W
and outside D_c, with low root until c.

Indeed take the first step from the low
representative. It stays in T and cannot
reach c. Carry the match along the chosen
path in W. An earlier later root is impossible
by higher separation. At a return to the
starting symbol use the original low
representative. At the opposite symbol
use that symbol on the original parameter.
Both replacements are valid by the parameter
assumption. The replacements use the
corresponding representative **before**
taking the prescribed step. Until a visit
to the opposite symbol, the matching side
stays in T. Such a visit is necessary by
higher separation at the endpoint.

Take the last such visit. Any subsequent
reset to the low representative would stay
in T until the end, impossible. Thus after
the first step at this visit all subsequent
proper roots are low. Entry into D_c there
or at any following point would persist
to the endpoint, also impossible. This
proves the lemma. In particular possession
of a low representative is used for only
one of the rows.

The [Lean proof](SoleUniformSlot.lean)
gives the same conclusion by induction on
the route starting **after** the first step.
Its a denotes the low representative, b
the opposite symbol on the original argument.
The two reset hypotheses apply throughout
the wide set W. The proof only needs the
first matched position in D_c.

## 3. Concrete paths

Run the argument twice in the
[setting of §3 of the two-part test](2026-12-14-sole-uniform-slices.md#3-the-concrete-sets).

| Application | E | F | X | Y |
|---|---|---|---|---|
| Ground | K(1,j) | K(i,0) | K(u,0) | K(1,v) |
| Unary | U_j | Z_{i−1} | Z_{u−1} | U_v |

Use exactly the routes to marks and
continuations of [§4 there](2026-12-14-sole-uniform-slices.md#4-following-either-mark-to-its-target).
They have low proper roots. In particular,
within V a branch carrying the chosen mark
is a nonstack. A turn toward an operand
at a nonstack operator with p prefixes is
Rt followed by dp left choices. At a
numerical high N it is dN left choices
on the ground and Rt then dN left choices
in the unary argument. The initial
entrances exclude the opposite symbol
through the turn to the slot or the
additional operator at f=2, regardless
of the mark within it.

For parameter recovery use the
[right-turn lemma](2026-12-14-sole-uniform-inherit.md)
with the same enlarged allowance (h+5)².
Its two templates apply to the remaining
route from the selected position and
the standard X route from a matching
current symbol. Both accept parameters
in W. The proof uses least-size representatives
in W. Thus the parameter assumption in
§2 holds even after first leaving T.
For a ground comparison there is no
parameter to recover.

A useful further exclusion holds at the
**record** of a chosen Y and thereafter.
The term there belongs to D_X. In the
ground calculation it is a positive K,
in the unary calculation only U can be
added at high indices by the mixed product.
There is no X. This includes the possible
mark at the second spine product, and
low steps preserve D_X until Y. Under
the assumed low match of our starting row,
the opposite row cannot equal a low term
in D_X by the two-intermediate-set lemma.
We need only exclude such a match on the
opposite symbol on the original argument
in T. Thus no visit of §2 can occur in
this portion. This also handles the case
when the record itself is already the
endpoint. At X the record is the endpoint.
In what follows we only need the routes up
to the records.

## 4. From F to E

Suppose the F row has the low representative
in §2. At the necessary visit the suffix on
E cannot begin with d−1 left choices. These
would give F_j or Z_{j−1}. For c=Y this is
in D_Y. For c=X we chose C>0 and j<u,
so this is in D_X. Also the suffix cannot
**finish** by fewer such choices. Those
positions are attachments with low root
on E. Consequently the suffix begins with

    L^s Rt,    0≤s≤d−2.

In E this turns into the argument at e=d−s.
By the last-visit lemma its result must be
outside D_c. Thus V_e must carry c in the E
assignment. For e≥3 this follows directly
from the two coordinate bounds. At e=2
the unary choice also gives V₂ directly.
On the ground the right child uses a layer
on F_j and the V₂ value. If V₂ supplies a
stack, the corresponding product can use
Q and its right child. In either case no
missing mark can be created. Indeed F_j is
already in D_c as just checked. At a stack
argument a mixed layer adds only diagonal
or small K. At two nonstacks there is no
new K. All indices at small minima or in
the zero column are therefore bounded by
the V₂ records, F_j and the fixed exceptions.

We show where this turn is possible on
the F route. Use the first-start tests of
[§§3–6 of the turn proof](2026-12-14-sole-uniform-turns.md#3-starts-on-the-ground).
A match to E needs the first start after
**exactly d−1** left choices, with the
test there for F_j or Z_{j−1}. Those tests
use only a short route to a later target,
no return to the parameter and the stated
entrances. These properties hold up to
the Y record too, by §3. Here are details
at the additional ends.

* A turn at a high numerical operator
  in the unary argument would have a start
  already at distance s<d−1. In particular
  the next left choice would reach the
  parameter too early. A ground high
  operator on a nonstack has no right
  choice in the route.
* Reaching the record by s≤d−2 left
  choices before that first turn is
  impossible. At X or the first orientation
  (v+1,t) of Y there is a start already
  at that distance. At (t,v) the first start
  is dt−1 **further** steps away, too late
  from a proper preceding point. This is
  the low-on-high entry of the table. In
  particular t=1 causes no exception. If
  the endpoint comes first its later symbol
  is already impossible against a low E
  attachment. No position at or after the Y
  record needs separate testing by §3.
* For the initial extra layers after
  entering a slot or for layers after
  an earlier right choice the prescribed
  moves to the operand are all left.
  A turn cannot be made there. At f=2
  the extra high operator at the entrance
  itself was excluded. A Y mark on the
  spine therefore needs only the entrance
  and record exclusions.

It follows that the first right choice
on this suffix must be the route into the
operand at a **star operator w**. Its
exposed left child is stripped w. At this
turn there must be a start exactly

    g=d−1−s−1

steps into w. In particular 0≤g≤d−2.
The candidate list of the turn proof gives
exactly condition 1 of the F test. On the
ground this follows by alignment of the
first two long runs. In the unary application
use the right witnesses on the recovered
parameter. The estimation of consecutive
left choices gives s≤l. Finally the slot
at this turn has number d−s=g+2 and must
carry c as just shown. These are all three
conditions for rejection, a contradiction.

## 5. From E to F

Consider C>0 and a low representative of E.
By the entrance exclusions, §3 and the same
start tests, the visit of §2 to F must occur
at a high operator N acting on a star b
on the selected route. For clarity the new
endpoint options at Y make no difference
to this use of the table. An X record is
a start, a positive record has a start
either there or dt−1 further on, and a
fixed low end is excluded by the same
bounded tests. The type at any proper
start on the route before reaching the
record can only be H(N,b), since a
numerical pair cannot contain another
record as a proper subexpression. At a
right turn through a star operator a
left choice leads into the unselected
operator one step later, so such a turn
cannot itself be the required start.
At internal positions in a large block
use the bounded continuations and zero
test on the ground. In the unary argument
a left child still on the route cannot
equal the parameter.

The second start required at distance di−2
gives dN+μ(b)=di−2. In particular N≤i−1.
On the ground transfer dN left steps
from H_N on b to F_i. In the unary
calculation transfer Rt and dN left steps
from the product on b to Z_{i−1}. In each
case the selected track is then at stripped b.
The other track has completed N of its i−1
outer layers.

**The operand must be rigid.** On the ground
the right observation on the last of the dN
steps from F_i is n_{N−1}. All the inner
body results here are rigid since d≥3.
In H_N the first product in its innermost
layer is the product of b with n_{N−1}.
With a prefixed b that product has a
nonstack right child after exposure, not
this stack. Indeed at one prefix use Q,
and at more prefixes use the mixed formula
with positive right stack. Similarly on
the unary track the last observation from
the F opening after the initial Rt must
be σ^{N−1} r. With a prefixed b the first
product in the innermost layer takes b as
operator and σ^{N−1} r as operand. Its
right child would be rigid by the formula
on two nonstacks. This checks the prefix
exclusion at the specified large N.

There are now a left steps before entering
the innermost body of F and a further d−2
to the second product. Compare the prescribed
directions from b. Before the first right
choice, left steps have exactly the costs
of the test unless one of its conservative
rejections is used. At an interruption by m
use just the indicated initial left steps.
By §2 every position after leaving F must
be outside D_c.

* At m the matching side is at the second
  product for F, stripped as usual. It can
  only have c from the part through V₂.
  This includes a possible mark at that
  product itself.
* At a right choice before a with s mod d
  equal to d−1 we would turn into the stack
  n_{N+⌊s/d⌋} on the ground, or into the
  corresponding prefix on the original
  parameter in the unary calculation.
  A stack cannot follow the prescribed
  direction into a nonstack. The parameter
  and any prefix on it are in D_c. All
  other offsets before a were rejected.
* At a right choice after reaching the body
  but before position m the matching side
  turns at f=d−(s−a)≥3. At f≥4 the
  value must carry c from V_f. At f=3
  the ground product can include its
  preceding product, as in the entrance
  calculation of the two-part proof.
  Thus the part through V₃ must carry c.
  In the unary calculation V₃ alone
  supplies this value. The larger part
  is safe for both.

These bounds on the coordinates are the
part estimates of [§5 there](2026-12-14-sole-uniform-slices.md#5-why-the-part-suffices).
In each case the necessary test would have
rejected. This proves the E assertion.

## 6. Decision and examples

The two exclusions give separation at
the current stage. Descend at an arbitrary
finite ceiling as in the earlier proofs.
All finite proofs survive some such ceiling.
Use the ground and then unary deletions of
[§6 of the two-square argument](2026-12-14-sole-uniform-both.md#6-the-decision-and-the-missing-case)
and finish with its finite comparison.
The transfer to βη uses [C121](../research/claims/C121.md).
Every threshold and test here is effective
given the letter and the two input words.

For both examples in the introduction take

    B = (y² x) y,     D = (y y) (y³ x),
    V₂ = B D,        V_d = (x x) (x y).

Use d=3 or use d=5 with V₃=x (y y) and
V₄=x ((y y) y). In each case C=0,R=1,
A₀=1,G=2. The E row passes with the
initial X. In F choose Y at D. Its only
ancestor in V₂ is the application with
operator B. Here g=0, type K(j,0) and
l=d−1. But the required E slot is then
V₂. Its E assignment does not carry Y.
Indeed B there contains the high-on-zero
y x and D contains one also, but neither
has a positive mixed high and low pair.
The new F test passes.

The growth of the exceptional sets in the
cancellation example is therefore compatible
with a uniform decision by a different
test. Neither statement settles the
[general question](../research/questions/Q005.md).
