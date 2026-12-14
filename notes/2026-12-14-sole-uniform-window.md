# Testing both children at symbolic indices

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-window-route.md) · ordinary argument

Use the setting, tests and notation of
[the slot proof](2026-12-14-sole-uniform-slot.md).
For a finite integer L≥0 we give an effective
strengthening. At every **remaining** possible
intervention compare the two whole values by
projections of length at most L. This includes
their children off the selected route. A single
finite test works at all sufficiently large
stages, with a computable threshold.

Thus for P x y=x (y x V₂ … V_d), d≥3, one
may take L to be **any computable function
of the letter** and use this syntax test at
the simultaneous positive tie. Whenever it
passes in both rows and both applications
there is a uniform βη decision on the two
words, including divergent ones. One may
instead supply L as part of a certificate.
An unbounded search for L is only a partial
method. No assertion that the test always
passes is needed.

## 1. Products with a delayed layer

Write D(q,l,t,b) for the following value,
where q is either absent or a rigid term.
For 0≤l≤t put

    X_k = n_k if q is absent, otherwise σ^k q,
    D(q,t,t,b) = b,
    D(q,l,t,b) = A*(X_l,D(q,l+1,t,b))    for l<t.

A nonempty delay is rigid. Indeed A* is
rigid on **any** two values here. The first
spine product can be a stack or a nonstack.
If a stack, it is positive, since the only
stack result of multiplication comes from
a zero operator and adds one. The second
product in that case is a prefixed nonstack.
A first nonstack gives a rigid second product.
The third is therefore rigid and the remaining
arguments attach by J.

Use exactly the products of [the two-square
proof](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself)
including the designated S. The following
formulas permit evaluation with l and t
still symbolic. A dash denotes absent q.

* Keep the zero and rigid operator clauses.
  Two stacks with positive operator give
  σK as before.
* For n_t on a nonstack b=σ^k u, t>0,
  give σU_k(u) at t=1. At t>1 give
  σU₀(D(–,1,t,b)). This is the delayed
  last layer because the previous layers
  have rigid result.
* A nonstack operator σ^p r, p>0, on a
  stack n_j gives Q_j(r) at p=1 and
  Z_{p−1}(r) at p>1,j=0. In the remaining
  case p>1,j>0, and also on **any nonstack**
  b for p>0, give

      J(r,D(r,0,p,b))

  using b=n_j in that remaining stack case.
  To check the formula, multiplication at
  positive count first inserts the layer
  at p−1 in these cases. It is rigid. The
  remaining products insert successively
  smaller layers on nonstacks, ending at J.

To expose J at Q_j, Z_p and S_p the left
child is r. The corresponding right children
are A*(r,n_j), D(r,0,p+1,n₀) and
D(r,0,p,σ^p r). At U_j use its template
A*(n₀,σ^j r). At K(p,j) expose
D(–,0,p,n_j), including the one unary
opening at the root if needed. These are
equalities of actual syntax on expansion
of D, following from the preceding products.

**Finite inspection.** D is an abbreviation.
To read a rigid root name, first replace
an outer nonempty D by just its first
layer, with its second argument still
delayed. The product algorithm reads only
the stack or nonstack sort, indices and
prefixes of its inputs. It does not read
a rigid root inside a product, even for
a designated square. It therefore evaluates
each written A* in finitely many operations
on these descriptions. If a positive
mixed product would use many layers, the
output uses the displayed D abbreviation.

Evaluating the outermost A* always produces
an explicit rigid root, never another D
at that root. Indeed the last application
has rigid result and the rigid results in
the product table have explicit root
J, Q, Z or S. These latter three give J
in a single opening. In particular reading
a literal tag and exposing J each terminate.
Stop at a rigid hole and at stacks. This
calculus uses no bound on the size of the
fully expanded arguments.

## 2. Expressions for the two sides of a match

Use the applications of §3 of the slot proof,
first on K and then on U,Z. Choose a mark
as in that proof. In the unary calculation
use a single opaque rigid hole r on both sides.
The resets of the transport lemma justify
the same parameter at a possible match,
even when the matching positions are in W.
We construct expressions only for positions
still allowed by §1 of the slot proof.

### From F to E

A possible last visit occurs s=d−2−g left
choices before a particular star turn.
The competing term is E_j, meaning K(1,j)
or U_j(r). Keep the preceding positions
of the last **at most d−2** consecutive
left choices on the chosen route, in order.
The bare current position is available too.
The following updates compute this list
without taking a variable number of steps.
When told to keep the end of a layer
A*(a,b) on a nonstack b, take the d choices
in that layer and retain the last d−2
positions before arrival at stripped b.

* On entry to V₂ in F, keep the end of the
  layer on its value b with a=n_{i−1} on
  the ground or a=σ^{i−1}r in the unary
  application. The additional large operator
  has i layers on this route. The full list
  of its earlier positions is unnecessary.
* On entry to V₃ on the ground keep the
  end of the layer on its value with a the
  stripped second product of F. That product
  has exactly one prefix since n_i is the
  operator. All other entries after a right
  choice start with an empty list.
* Going to the operator gives one more left
  choice. Keep the preceding position and
  truncate the list. A zero operator on the
  chosen operand leaves it unchanged.
* At n_t on a chosen operand b, t>0, keep
  the end with a=n_{t−1}. This includes
  t=1, for which the first position can
  be U rather than the written layer.
  The first step exposes that layer,
  and we need only the last d−2 positions.
* At σ^p w on the chosen operand b with w
  rigid take the right turn and discard
  the list. For p>0 keep the end with
  a=σ^{p−1}w. This includes every high
  numerical operator in the unary application.

Each update follows from the exact routes to
the mark in [the turn proof](2026-12-14-sole-uniform-turns.md)
and the product formulas above. For s=0
compare the current position itself. Otherwise
the position s steps earlier is in this list
or there are insufficient left choices.
There is no other candidate at this turn.

### From E to F

The required proper position is the product
at H(N,b) with b a star and

    μ(b) = d(i−N)−2,      N≤i−1.

We may compare stripped b directly with

    D(–,N,i,n₀)       on the ground,
    D(r,N,i,n₀)       in the unary application.

Indeed take dN left choices on the ground
or a right choice and dN left choices in
the unary problem. On the candidate side
these give stripped b. On the other side
they give exactly the indicated continuation
by §5 of the slot proof. In particular for
N=i−1 this is the innermost body itself.
Both sides are still in W at these endpoints.
Before them the candidate track follows the
chosen route to the operand. On the other
track the initial layers have only ordinary
attachment positions before reaching the
displayed continuation. All required steps
are available at the ceiling.

## 3. The finite test

Every index in §§1–2 is a natural constant
or i plus an integer constant. Accompany
each by the pair (0,b) or (1,b), respectively.
Use lexicographic order and addition of
integer constants. This is closed under
all the computations. Indeed application
tests the sort and zero or one, and otherwise
uses copies, successors, predecessors and
the layer endpoints. No addition of two
large indices occurs. A strip gives the
entire count at once. The numerical and
route choices in §2 are the earlier finite
tests on the constant offsets.

For each candidate compare the two values
in §2, visiting all pairs through depth L,
stopping a branch on a mismatch, two stacks
or reaching a hole. Two identical syntax
trees need no test. At each position do
the following.

1. Different stack or nonstack sorts,
   different stack indices or different
   prefix counts exclude the pair. For two
   nonstacks strip the matching prefixes
   and stop if either rigid root is the hole.
2. While a comparison is known to be in
   W at the ceiling, compare literal later
   roots before opening. In the respective
   applications these are F_p for p>i and
   E_t for t>j, with the usual shift on Z.
   One later root forces exactly the same
   later root symbol by higher separation.
   A different symbol excludes the pair.
3. Take either corresponding exposed child
   as one step, including the subsequent
   prefix comparison at the new position.
   Continue the permission in step 2 only
   through steps at low or current roots
   known to be active or already literal J.
   For a conservative rule give up that
   permission on passing through any K
   in the unary application and any K with
   minimum >h on the ground. Also give it
   up after passing a matching later root.
   At a K with a zero or small coordinate
   the positive stop cannot intervene.

Step 1 remains valid after giving up the
permission. We can use **full** equality
for those observations, opening all rules,
even if the original comparison was at a
ceiling. Equality there implies full equality.
On terms over the hole every computation
before entering the hole commutes with rigid
substitution. The algorithm never looks at
the actual argument of that hole.

All these computations are finite at fixed L.
Keep the absolute values of all intercepts b
used, including in comparisons and layer
endpoints. Let M be their maximum together
with 1. For i>2M lexicographic comparisons
are exactly comparisons on the natural
indices. This gives a computable threshold
in addition to the earlier baselines. There
is no circular dependence on i. The finite
tree of tests is first built using pairs,
then its answers hold at the chosen indices
by induction through the computation.

If every candidate for this selection is
excluded, the necessary intervention of
§2 of the slot proof is impossible. Test
selections separately in each row and each
application. Passing this way or by the
previous exclusions suffices for the same
two descents and the final finite decision.
In the unary application require the actual
indices also to exceed the earlier bounds
depending on the ground restriction. This
argument gives no way of inferring equality
from a surviving finite test.

## 4. Scope

The [calculation](../experiments/sole_uniform/window.py)
implements these exclusions at L=6 on the
remaining examples of the slot test. It
inspects both sides of an intervention.
Of 54 compared pairs, 50 were distinguished
by prefix or stack observations, four by a
later symbol. The longest distinguishing
path had four steps. A separate evaluator
replayed those paths at i=31. This calculation
does not run the complete decision.

The [depth example](2026-12-14-sole-uniform-depth.md)
shows that no single fixed depth of these
observations works for every letter, even
at one set of offsets. Can the depth needed
for competing matches always be bounded
by a computable function of the whole
letter? The [one-letter problem](../research/questions/Q005.md)
remains open.
