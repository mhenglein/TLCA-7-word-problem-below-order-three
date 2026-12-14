# A duplicate at a shifted position

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-sibling-route.md) · ordinary proof, part 4

Use a tie with V₁=y. At both
sources take direct minimum
addresses to D. Suppose a minimum
word at the more expensive Q
requires a P hit after

    L^{df−n}        ground,
    R L^{df−n}      unary,

with 1≤n≤d−2. Assume there is
no literal D origin at the first
source in slot d−n+1. Then this
match is impossible.

Indeed the Q residual at this
position is the last n choices
away from the stripped result
w=A*(high,n₀), which is rigid.
These choices are on the left
spine of the layer with w as
second input. After n−1 left
choices this gives J(w,w), since
the first slot is y. On the P
side the same n−1 choices reach
the application at slot d−n+1.
Its operator is rigid since this
is at least the third slot and
the first y y gave a nonstack.
The right child is the value
of that slot at the P assignment,
which is old by the exclusion of
a D origin there.

On the other hand w reaches D
by the remainder of the selected
word after n more L choices from
the Q residual. This costs δ−n L,
where δ is the minimum cost from P.
In particular it costs strictly
less than δ. This contradicts
equality of the right children
by [part 1](2026-12-14-sole-uniform-sibling-distance.md).
This argument applies to any
intervening slots, without a
condition on the first column
except the numerical tie.

## 1. Two separated slots

For a family, use the notation
E_i,T_i and L_{i,j}=E_i T_j
of [the block proof](2026-12-14-sole-uniform-address.md#an-infinite-tied-family).
Choose j,k with 3≤j<k≤d.
Require

    V₁=y,    V_j=L_{a,b}(x,y),     V_k=L_{c,e}(y,x),

where all four exponents are
positive. Also allow replacing
the two distinguished slots by
just T_b(x,y), T_e(y,x).
The other slots can be arbitrary
subject to these two exclusions
in the whole A.

* The only occurrence of any
  T_i(x,y) with i≥b is the
  indicated one in V_j.
* The only occurrence of any
  T_i(y,x) with i≥e is the
  indicated one in V_k.

These tests suffice for the
uniform word decision. Indeed
the two second-column entries
are exactly b,e in both passes
by [the location calculation](2026-12-14-sole-uniform-address-paths.md#2-how-to-compute-the-sets).
The first-column entries might
change. Use the original procedure
in untied passes. At a tie, both
selected slots have a rigid
operator on their leading spine.
At the second source this follows
since y y gives n₁, its product
on V₂ is prefixed and the third
product is rigid, while k≥4.
At the first source it follows
as above. For T alone the path
after entering each slot is empty.
For L the rest is R L^d because
the selected E gives one prefix
in either pass. Thus after the
outside actions the words are

    L^{d−j} R z,       L^{d−k} R z

with identical z. At large H,
Q is more expensive and the
prefix above is forced for n=k−j.
Since d−n+1>j, the right child
on the P side is old, proving
the claim.

This settles the [last example](2026-12-14-sole-uniform-pair.md#exact-limit-of-this-test),
including both divergent words.
It also handles the four remaining
unary matches in the additional
sample of 98 letters. There the
slots are y,A′,T₁(x,y),C′,T₁(y,x).
At the four matched rows A′ and
C′ are the corresponding first
origins numbered 0,4,5,6 starting
at zero in the [generator](../experiments/sole_uniform/pair.py).
Neither creates another positive
second-column jump. In particular
the last operand of the power
product in origin 4 or 6 is a
nonleaf. The left spine does not
create another such jump either.

## 2. Any y-headed first slot at the last two positions

Allow V₁=y W₁ … W_s with arbitrary
s≥0 and arbitrary trees W_i. Take
j=d−1 and k=d, still d≥4. Use
the same block choices and the
same two exclusions of §1. Then
the decision still holds. This
can use a sibling beyond the
immediate observations of part 2.

At the first source the first
slot gives a nonstack product
since y is high. The second
product is rigid. At the second
source the first product cannot
be n₀ and the second product
gives a nonstack. The third is
rigid. Thus the same two minimum
words force the prefix in part 1
of this note with n=1. Write
u for the old parameter of Q in
the unary pass. On the forced
match the P parameter u′ is old
and ≈u by comparison of the
arguments of D. We must have

    P ≈ J(w, V₁*(z,w)),

with the indicated parameter in
the unary case. Here w is the
rigid high,zero evaluation at Q
and z=n_{f−1} or σ^{f−1}u. The
notation P on the left now means
the boundary name.

Let r be the actual last slot
evaluated at P, hence on u′ when
unary. It is old. We would have

    L^s r ≈ w,

since the right child on the other
side starts with rigid w and has
s applications. From w the direct
word to D inside the final slot
is R z′, with z′ empty or R L^d.
The cost of this word is δ−L.
In the unary case the endpoint
is D(u). The counterpart on r
must therefore reach D by

    L^s R z′.                                                (3)

By last visits to P,Q in (3) the
last hit must be P. Q has cost
greater than the entire word for
large H, and no hit after a right
choice can leave enough right
choices to reach D. In particular
the hit must be on the first s
left steps. The same argument
works for s=0, when the whole
word is already too short.

In the ground pass r has no such
hit. For the L block it has rigid
left child the unselected E, whose
left child after exposure is K(m,m).
That constant starts with d(m−1)
left choices through its outside
stack on a nonstack before reaching
the inner A value. No boundary
constant intervenes there. For
the T block alone the high power
of exponent e+1≥2 has outermost
stack n_m acting on a nonstack.
Its stripped result is a U with
dm left steps to its parameter.
At the root of T its one prefix
acts on n_m, and one left choice
gives this U. Increase m beyond
s+2 for both assertions.

In the unary pass the L block
uses first a J with unselected
E on the left. At E one left
choice gives S_m(u′), then u′.
For T alone one left choice
gives the high power of exponent
e+1 acting on zero, and another
gives u′. Indeed the outermost
operator in that power acts
on a nonstack. Thus P can only
occur on the walk from u′ itself,
possibly as its root.

At a last hit P(v) its parameter
is old by [the bound on arguments](2026-12-14-sole-uniform-address-transport.md#1-a-bound-on-changes-of-parameter).
The remaining suffix enters no
copy of v before D by the same
last-visit argument. It reaches
a D from the P opening, on v.
Even for a nonminimum suffix,
each new D in that opening is
on v and copying preserves that
argument. Hence v≈u≈u′ at the
free endpoint. After a further
d left choices from P(v) we
reach v. Thus u′ has a nonempty
left period, with P(v) on that
orbit.

This contradicts the low property
of [part 3 §2](2026-12-14-sole-uniform-sibling-period.md#2-unary).
That proof of eventual low counts
on any infinite left walk used
no slot hypotheses, only the
count bounds of the presentation.
Here use the high **free root D**
reachable from P(v) within two
right choices instead of the
prefix observation for S. A
sufficiently late point cannot
reach that root within two R
since its count exceeds 40B.
This proves §2.

For example with initial slots
y x, x and the two final L blocks
of exponents one, the leading
second-source product (y (y x)) x
can supply K(f+2,f) in the ground
pass. Its score f+1 still gives
a tie. The corresponding unary
product has two nonstack inputs.
Both tables remain all ones.
At the single layer before w the
right child is J(w,z). This has
cost δ, so the strict inequality
of §1 would fail there. But (3)
forces a P hit in just one left
step, impossible already at the
unselected E.
