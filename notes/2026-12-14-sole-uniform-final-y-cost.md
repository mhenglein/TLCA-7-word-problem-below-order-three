# The cost of seeing a stack

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-final-y-route.md) · ordinary proof, part 1

Use the products of [the two-bound
proof](2026-12-14-sole-uniform-spaced-products.md).
Keep d≥4, V₁≠x, V_d=y. We replace
V₂=x. Inside a slot call an
occurrence of x eligible if it is
the entire slot or is the immediate
**right** child of a product.
Assume there is such an occurrence.

Write c(T) for the minimum number
of left edges from the root of T
to such an occurrence, considering
the root of T eligible if it is x.
Use infinity for the empty set.
Thus

    c(x)=0,    c(y)=∞,
    c(B C)=min(c(C),1+c(B))   if B≠x,
    c(x C)=c(C).

Put ρ=min_t c(V_t). It is finite
and at most h. The key inequality
is that every slot which can
introduce a new stack has already
cost at least **one** left step
to enter, because the final slot
is y.

## 1. A property of paths

At J choose L or F as in the
[two-bound proof](2026-12-14-sole-uniform-spaced-products.md#2-shape-and-projections).
Strip nonstack prefixes including
at the start. For I a set of
stack indices define C(b,I) on
values as follows.

    A path to a stack with ≤b left choices
    has exactly b left choices and index in I.

Include the empty path. For b<0
the condition is vacuous. For
b≥0, C(b,∅) means no such path.
A smaller nonnegative budget than b
satisfies this stronger condition
if C(b,I) holds. Work first with
full openings. Inactive names can
only remove observations.

We will use the following facts
at all 0≤b≤ρ.

* A delay D(–,l,t,v) preserves
  C(b,I) of v. So does D(u,l,t,v)
  if u satisfies C(b−1,I). For
  a single layer A*(a,v) the
  same is true at any stack a,
  or at a nonstack a with
  C(b−1,I).
* A product on v satisfying C(b,I)
  by a positive stack, or by a
  nonstack with C(b−1,I), has
  C(b,I). A zero operator also
  works if I is empty or v is
  a nonstack.
* On a stack x assignment and
  nonstack y assignment v use
  the following **slot rule**.
  If c(T)>b and v satisfies
  C(b,∅), then T* satisfies
  C(b,∅). If instead c(T)≥b,
  x=n_i with i>0 and v satisfies
  C(b,{i}), then T* satisfies
  C(b,{i}). With two nonstack
  assignments satisfying C(b,I)
  the result satisfies C(b,I)
  with no condition on T.

Here is a simultaneous proof,
to handle references to the same
letter in the layer calculation.
Restrict the definition first
to paths of length at most q.
At q=0 a layer is rigid. At
larger q **first** prove the
single-layer assertion, using
only the assertions at q−1.
It needs the hypotheses only
through q−1. At b=0 use the
actual F to v. Otherwise v is
a nonstack, since it satisfies
C(b,I) even at length zero.

The first product on the spine
is then rigid. Following left
choices all the way takes d to
its stripped operator v, which
gives the claim for these paths.
After m left choices, 0≤m<d,
the next F sees v for m=0.
For 1≤m<d it sees the slot
V_{d−m}, with one qualification
at m=d−1. Consider only m≤b.
At remaining budget b−m the
slot has C(b−m,I) through q−1.
Indeed with a stack first input
use c(V_{d−m})≥ρ>b−m and the
empty-set slot rule, since v has
the stronger bound b. With a
nonstack first input use the two
nonstack rule, since b−m≤b−1.
At m=d−1, for v=σ^p u′ the
actual F gives the p layers
D(u′,0,p,−) on this slot. Use
the delay assertion at q−1.
This proves the layer claim also
when the first product is a
named square or acts on a stack.

It follows by finite iteration
that nonempty delays preserve the
bound. In fact every layer can
reduce the required path length
by one on its operand, down to
the vacuous requirement at length
less than zero. At q=0 the same
conclusion uses rigidity. The
product assertion now follows
at q. For a positive stack use
its delay with prefix stripped.
At a nonstack operator σ^p u
use J(u,D(u,0,p,v)) and the
two path bounds. This includes
the openings of S,Q,Z. At zero
the only possible change on a
stack is an index increase,
excluded in the stated cases.

Finally prove the slot assertions
at q by structural induction.
For two nonstacks the product
assertion applies directly.
With x a stack use the same
budget on the right subtree.
If the left subtree evaluates
to a nonstack it is not literal
x. Thus at positive budget the
induction hypothesis at b−1
applies to it. At zero budget
no such hypothesis is needed.
A zero operator in the empty-set
case is allowed. In the singleton
case no zero operator occurs,
since both initial values differ
from n₀ and no application gives
n₀. The leaf cases are immediate.
This completes the induction at
each q and proves the assertions
at all lengths.

One useful consequence is that
**any** list of more than q
layers with stack first inputs
admits no path of length through
q and left cost through ρ to
a stack. Use C(ρ,∅) with the
length decreasing at each layer,
regardless of the end. For
ordinary products on nonstacks
where the input hypotheses are
given only up to a fixed length
we use the same finite assertions.

## 2. Reading a positive block

Consider A*(n_i,z), i>0 and z
rigid. At an eligible x of minimum
cost ρ in V_t there is an actual
readout

    L^{d−t} F followed by a path inside that slot.

Use the left choice at a nonstack
operator, and the [consecutive
rights](2026-12-14-sole-uniform-rightmost-ground.md#1-a-right-walk)
to the operand at a right edge.
No left edge on this path takes
a literal x as operator. Every
other operator is a nonstack
since all nonleaves here are
nonstacks of count through one.
All positive stack actions on
stack operands here use K(i,i).
Thus all required openings are
active. The readout gives n_i.
Following the first F it costs
exactly ρ left choices and at
most h(i+2) choices in all.
It does not enter z. At t=1
the first product uses rigid z
so the same F is available.

Conversely take any position
within a complete positive block,
start with F and use at most ρ
left choices after it and at most
q further choices in all. Suppose
more than q layers follow that
block. The slot rule and the last
consequence of §1 show that any
observed stack must have index i.
For fixed i, which positions admit
such a path to n_i is independent
of the end of the long list.
Indeed z has the same available
short observations for this test
in the following sense. One may
treat z as an opaque rigid input
when asking for paths to stacks.
On reaching it no such path
remains, by §1. Before that all
terms use literal substitution
on a rigid parameter and exposed
children specialize literally.
This also follows from the
product inductions and applies
under all the ground ceilings.
In particular the direct slot
calculation has only n_i as a
stack result of a subtree. The
path to
the prescribed n_i is always
present. When comparing different
runs use the **same** ground
ceiling for all other paths.

For q=h(i+2) let e_i be the last
position with such a readout.
It exists by the construction
above. The value of e_i need
never be computed.
