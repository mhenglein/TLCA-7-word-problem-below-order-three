# The presentation for first returns

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-exits-route.md) · ordinary proof, part 1

Take P x y=x A, A=y V₁ … V_d, d≥1.
Here assume V₁≠x, at least one
bottom x x or y y, and at least
one bottom x y or y x. The other
cases have [earlier decisions](2026-12-14-sole-uniform-guide.md).
A bottom is a node with two leaf
children. Use h=height A counting
leaves at zero. Set

    W=h+6,     B=4W,      J₀=4B.

## 1. Counts, products, and rules

Use [the short table](2026-12-14-sole-uniform-brief-counts.md).
When d=1 its One case always applies.
Indeed a right comb or a chain above
a single leaf triple (α β) w would
have just one bottom. When d=2 we
have Two, since a list of leaves
also has just one bottom in A.
At d≥3 use τ(i,j)=1 throughout
on a positive stack n_i acting on n_j.

Use [the whole product presentation](2026-12-14-sole-uniform-brief-products.md)
§§1–2, with no assumption about
the four evaluations in that note.
At d≥3 its same proof applies.
A never gives a stack. In fact on
all assignments the first product
cannot be n₀, the second gives
a nonstack and the third is rigid.
In n_{i−1} · A(n_{i−1},n_j) a
positive stack gives one prefix
on the resulting rigid name and
zero adds one prefix. This proves
the table in this case. Use the
word representative H_i(n_j)
there for every K(i,j), giving
realization by successive contractions.
The K equation then follows by
cancellation. Thus all the exactness
checks of that proof apply at any d.
In particular comparison of evaluated
words is exact for unrestricted βη
by [C121](../research/claims/C121.md).

Recall the rigid symbols, with v
an arbitrary value and u rigid.

    J(u,v)          application with rigid operator
    K(i,j)          stripped n_i · n_j, i≥1
    U_{i,p}(u)      stripped n_{i+1} · σ^p u
    C_{p,j}(u)      σ^p u applied to n_j, p≥1
    S_p(u)          square of σ^p u, p≥1.

A nonstack σ^p u has count p,
with σ⁰u=u. In A* use S at syntactic
bottoms with equal leaves and a
positive nonstack count. Otherwise
use the ordinary product, including
U,C,K literally. A product of two
nonstacks inserts only S names,
of index through the maximum of
the counts. On such inputs all
nonleaves have rigid results. The
product retains both rigid inputs
as subterms, since its left child
is the stripped operator and the
right side uses the operand in a
list of layers. Each layer on a
nonstack second input retains its
stripped term through its first
product, even when that product
is C or S on it. Similarly U or C
keeps the stripped nonstack input
in any mixed product. This proves
retention of every literal name
introduced by the evaluation.

## 2. Exposure

Each C or S opens to a J with
left child its parameter. A U
opens to a sequence of i+1 layers
on a nonstack. Each layer has
d left steps to the stripped
second input. Only its first
product along the spine can have
a named root instead of a literal
J on that path, and this can
only be C or S. The only case
of a C there on n₀ would require
V₁=x, since the other assignment
is a nonstack and no product gives
n₀. Thus the C on this path has
**positive stack index**. These
C and S rules will always be active
on the paths used. A use there
may be replaced by its J opening
to give a literal path for every
active U template. Such edits
preserve congruence by the retained
equations.

A K rule can have another K at its
root only at (1,0). At i>1 its
root is U because A is a nonstack
even for the short cases in use.
At i=1,j>0 the first product of A
gives a nonstack, so later applications
have nonstack operators. With just
one slot take the stripped U. At
(1,0) a lone K arising after stripping
has bounded subscripts and is a
fixed alias. Substitute it throughout,
leaving an inert constant in case
of a self alias. An outer U,C or S
in a K definition can be exposed
once to give J. For the ground
pass all unary rules are active.
For the unary pass only a bounded
set of K definitions is needed,
and the root edits for them will
be made before choosing high cutoffs.

Consequently we may use common
reducts and projections to both
children at an exposed J, and
strip positive prefixes. Each
operation preserves equality at
a fixed selection of rules. Inert
roots match only the identical
symbol. An active unary has a
positive path to its parameter.
For clarity, the numerical calculations
below read **unedited** rule bodies.
A needed occurrence under an active
unary can be reached by its parameter
path. A root name being inlined
can use its own opening immediately
without a projection. This changes
neither the validity of a projection
route nor the equality being tested.
Only large boundary names need to
be detected as endpoints. The
edits just described never inline
such a name.

## 3. The two passes

A rule calls every literal name in
its right side on a fresh rigid
parameter, or in its ground right
side. This includes nested names,
and does not look inside the actual
parameter. Those subterms were
already present. Keep all calls in
a directed graph. Mark two families
of boundary names in each pass.

| Pass | First family | Second family |
|---|---|---|
| ground | M_n=K(1,n) | F_n=K(n+1,0) |
| unary | R_n=U_{0,n} | Z_n=C_{n+1,0} |

Use n≥1. Treat the low exceptions
at n=0 separately as ordinary
unmarked names. In the ground pass
all unary rules stay active. In the
unary pass hold the resulting ground
and stack restriction fixed.

A first return is a nonempty call
path from a marked name to a marked
name with no internal marked vertex.
For each large n we need the largest
index in each destination family,
starting from the specified source
of index n. We may ignore returns
through B, meaning those whose
**output index** is ≤B. Each larger
maximum in the tables will be
attained by an actual projection
path to the destination from the
source opened on a formal parameter.
The path uses active intermediate
unmarked rules. It can also pass
through a low marked unary on the
way to its parameter. Keep all
such low rules active.
See the [ground calculation](2026-12-14-sole-uniform-exits-ground.md)
and [unary calculation](2026-12-14-sole-uniform-exits-unary.md).
