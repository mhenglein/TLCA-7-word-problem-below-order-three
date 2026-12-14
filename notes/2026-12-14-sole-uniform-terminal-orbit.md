# A periodic left walk bounds the strip count

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [part 2](2026-12-14-sole-uniform-terminal-read.md) · ordinary proof, part 3

Keep the same systems as in part 1,
including V₂=x. Work in either
pass and use the same a of level g.
In this part the second argument
is a nonstack σ^p v, p≥0, with
v an arbitrary rigid term.

## 1. What a period implies

Let L take the exposed left child.
At a free unary we can also take
its parameter. This is well defined
on classes. For a rigid class having
a positive period P under L,
every point on the orbit has a
representative with all prefix and
unary counts through 8B. Here a
unary count is p at U_{i,p}, C_{p,j}
and S_p. This assertion also holds
in the ground pass, without a bound
on the stack indices.

Indeed from any representative the
left walk reaches a ground constant
in finitely many steps. Otherwise
it would stop or descend through
infinitely many proper subterms.
A J goes to its literal left child.
A unary reaches its parameter by
its literal path or the free step.
Hence the orbit contains an active
ground K, using the edited rules
in [the presentation](2026-12-14-sole-uniform-exits-system.md#2-exposure).
Its opening has counts through 4B
even after the edits. The [run
bound](2026-12-14-sole-uniform-second-origin.md#1-an-argument-of-smaller-size)
for absolute counts adds at most
4B along any further uninterrupted
left walk, including across ground
openings. Thus all orbit points
have the asserted representatives.

In the ground pass, if P≤P₀ for
some fixed P₀, these representatives
can even be chosen from an effective
finite list independent of g.
On a periodic orbit no start H_t
as in [part 2](2026-12-14-sole-uniform-terminal-read.md)
can have t>P₀+2. Its first t−1
blocks already show distinct stack
levels in slot two. Thus K(i,j)
on the orbit has i≤P₀+2. If j>0,
the d(i−1) outside left choices
reach A*(n_{i−1},n_j), and d−1
more reach the stripped first
product H_j. This forces j≤P₀+2
as well. The special low alias
at (1,0) can be treated by its
replacement throughout. Take all
such pairs, and their first P₀
left derivatives in the full system.
They contain representatives for
the whole orbit. A missing K rule
could only stop an infinite walk.

## 2. Recognizing the occurrence of x

Put

    q₀ = 40B+4,           P₀ = d q₀.

Suppose v is periodic of period
through P₀. Evaluate any subtree of
V₁, or any initial segment of its
left spine, on a and σ^q v with
0≤q≤q₀. If it contains x, its
value cannot equal a value from
a y-only expression of height
through h on any σ^p v with p≤q₀.
Nor can it equal an orbit point.
This holds for all sufficiently
large g effectively.

For the unary pass choose a
representative of v as in §1.
On two nonstacks every nonleaf
evaluates to a rigid term.
Y-only calculations have counts
through q₀ throughout, by the
two-nonstack product estimate.
The value with x can exhibit a
prefix on u of count ≥g−2 in
at most h+3 right choices. On a
single x take the prefix directly.
In a product with operator x use
the high action of [the observation
proof §2](2026-12-14-sole-uniform-second-origin.md#2-how-the-second-slot-reveals-high-actions).
With the high leaf as operand take
R and use that same proof for
the delay, or take the child itself.
Even with designated squares the
high operator still works. At any
remaining ancestor the stripped
subexpression is reached by L
or by R and the d steps per layer
on the nonstack. The same choices
from counts through q₀ can reach
only counts through q₀+4B(2h+7).
Require g−2 above this bound.

For the ground pass use the finite
representatives in §1. The y-only
expressions thus give a finite
list of terms before opening,
as do the orbit points. To find
x in the other expression choose
the first x. A nonleaf is a
nonstack since no stack can be
zero. A high operator gives a run
H_g. From a right operand which
is x itself, with the operator a
nonstack of count p′, take R. This
gives n_g directly when p′=0.
Otherwise d p′−1 further left
choices lead to H_g, as in step 4
of [the path](2026-12-14-sole-uniform-terminal-trace.md#1-the-path).
For an x-containing nonleaf used
as operator take L. As operand
of a nonstack use R followed by d
choices per layer. The bound p′≤q₀
holds since a positive stack
creates just one prefix and zero
operators are absent. Thus at most

    (h+2)(d q₀+2)

choices suffice. All high runs
here are active, since a zero
operand is impossible. Use the
fixed-position argument of part 2
on this finite list with that
choice bound in place of m₀.
It excludes both a literal high
stack and a run, proving §2.

## 3. Comparing two delays

Suppose two final layers agree,

    A*(a,σ^p v) ≈ A*(a,σ^q w).

After d left choices v≈w. Replace
w by v by congruence. Set

    T_p = V₁*(a,σ^p v).

This is a nonstack in both passes.
The first product in the layer
therefore has the form J(v,D_p(v,T_p))
up to exposure. Its right child
must agree with D_q(v,T_q). If
p<q take dp left choices on both
stripped children. This gives

    stripped T_p ≈ E,      L^s E ≈ stripped T_q,
    s=d(q−p),

where E consists of the q−p layers
at levels p through q−1 on T_q.
Each of these layers uses two
nonstacks. Every right observation
on the s left choices is a nonstack.

Write V₁=z M₁ … M_l with z a leaf
and l≥1. First suppose z=x.
In the unary pass l choices from
either T result reach u with a
high operator immediately before
arrival. The longer route from E
would give a high observation on u
from u itself, impossible by the
size bound of part 2. In the ground
pass l−1 left choices reach H_g
from either result. These two
runs in the common walk are
s choices apart. If s>l+d the
first compulsory zero is among
the nonstacks on E. Otherwise use
the bounded shift exclusion of
part 2, enlarging its shift bound
to l+d. This settles z=x.

Suppose z=y. Now l choices from
either result reach v. The two
routes give a period s on v. In
particular the first application
of y in T_q lies on the orbit.
Indeed it is at position s+l−1
on the walk from E, whereas v
is already reached at position l.
If q>q₀, that first product
exhibits a prefix of count q−2
within two right choices by the
same high-operator test. In the
ground pass also, the test applies
to a nonstack action, since all
C are active and the next-to-last
layer gives a literal second slot.
This contradicts §1, since the
8B representative could reach at
most 8B+20B. Thus q≤q₀ and s≤P₀.

Take the least t with x in M_t.
The j-th application in T_q is at
position s+l−j from E, counting
from one. If t≤s, the application
at t is on the orbit by the same
position calculation. It contains
x, contradicting §2. If t>s, it
agrees with the application at
t−s in T_p. That earlier segment
contains only y, again contradicting
§2. In this argument all segments
headed by nonstack y have rigid
results, so stripping changes
none of the application comparisons.

This proves p=q by symmetry. Hence
a final layer on a nonstack recovers
its **whole** second input, with
no bound on the original prefix or
on the complexity of the parameter.
