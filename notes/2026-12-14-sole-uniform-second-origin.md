# A high observation cannot return to its own parameter

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-second-route.md) · ordinary proof, part 3

Use the unary pass at the fixed
ground restriction in the
[first-return system](2026-12-14-sole-uniform-exits-system.md).
No slot restriction beyond that
system is needed in §1. All
equalities here are at the chosen
ceilings. A parameter can contain
arbitrary names, including active
ones and large free unary names.

## 1. An argument of smaller size

A high observation means one of

* a positive prefix of count p
  on a rigid argument,
* a free unary root of count p
  on a rigid argument.

Count a unary by p at U_{i,p},
C_{p,j},S_p. A projection path
starts on a rigid term u. Expose
J to take L or R. Strip ordinary
prefixes on the way, retaining
a final prefix if required. At a
free unary one may also take its
argument, counting this as L.
These projections, including
the final observation and its
argument up to equality, are
invariant under equality.

**Claim.** Suppose the path uses
at most r right choices and
observes p>4B(2r+2). Then the
argument class of the observation
has strictly smaller minimum
representative size than the
class of u. In particular it
cannot equal u.

Choose a representative t of u
of minimum syntax size, counting
all nodes including arguments.
Let G(k) require that every
occurrence of a unary label of
count above k and every nonstack
prefix count above k have stripped
argument a proper rigid subterm
of t. Initially G(4B) holds.

The [bounds for old arguments](2026-12-14-sole-uniform-address-transport.md#1-a-bound-on-changes-of-parameter)
carry over with this new predicate.
Here are the details for prefix
labels. In a two-nonstack product
a positive prefix surviving anywhere
in the inserted terms is on an
input base at count no larger
than that input's count. Indeed
every nonleaf in a layer is rigid,
and the recursive calls on two
nonstacks only reduce the counts
on the two available bases. This
is the same induction on the sum
as for S occurrences. In a mixed
layer the only counts above B
arise on the incoming bare argument
with at most h additions by zeros.
In U only the first layer can have
such an incoming second argument.
In C only the first layer can
have a stack as second argument,
and its result has low count.
Thus in a unary opening of count p,
after the allowed edits the new
counts are through max(2B,p+2h),
and every count above 2B is on
the bare formal argument, also
for prefixes. Ground openings
use counts through 4B.

Consequently one exposure followed
by a choice, or a free-argument
step, takes G(k) to G(k+4B)
at k≥4B. A whole uninterrupted
run of L choices has that same
cost. In a unary walk only a
partial path before reaching
the argument needs the increased
bound. At the argument the
original bound holds. A ground
opening resets the bound too,
and at a literal J the choice is
a subterm. This proves the run
estimate by induction on its
length. Stripping is harmless.
There are at most r+1 such runs
and r individual right choices.
Thus the final observation is
on a proper rigid subterm of t.
This proves the strict decrease.
It applies to a visible **prefix
or free unary**. No claim of
invariance on active labels
is needed.

## 2. How the second slot reveals high actions

Now use V₂=x, V₁≠x, d≥3. Write
g for a large count. A product
with operator σ^g u, including
a designated square, reveals u
with count at least g−2 using
at most two right choices. Indeed
a free C already gives such an
observation. Otherwise expose
J(u,D_g(u,v)). Take R, then

    L^{d(g−2)+d−2} R.

The innermost layer gives a rigid
nonstack at d≥3. The indicated
second slot in the next layer
therefore gives σ^{g−2}u as
the actual right child.

Here and below a high observation
on u always means that its stripped
argument is u. Two other useful
instances are the following.

* In U_{i,g}(u) take the di outer
  left choices and d−1 more to
  the first product in A*(n_i,σ^g u).
  It has operator σ^g u, so the
  preceding test works. At a free
  U use that name immediately.
* In D_p(v,σ^g u) with p>0 take
  d(p−1) left choices and d−1
  more to the first product in
  A*(σ^{p−1}v,σ^g u). The same
  test works. At p=0 the prefixed
  input itself suffices.

The first product in these tests
has nonstack operator, hence a
rigid result. Every later slot
on that spine uses J. In particular
no opening on a possibly inactive
argument is being assumed.

## 3. A slot evaluated on high x and zero y

Let T be any subtree of A with
an x. Evaluate at σ^f u,n₀, for
large f. If T=y^a x it gives
σ^{f+a}u. In every other case
its result is a nonstack of low
count whose **stripped** term
reveals u at count at least f−2
within h+3 right choices.

Indeed a stack requires only y
leaves. A large positive output
count requires a chain of zeros
on the high leaf, so all other
counts are low. Follow any x
leaf upward through its initial
chain of y operators. At the
first application ending that
chain the high value either acts
or is acted on. If it acts, use
§2. If acted on by a stack the
stack is positive, giving U.
If acted on by a nonstack, take
R and use the second test of §2,
or the prefix directly at a rigid
operator. A designated high square
is also covered. These observations
start at the stripped product.

At the remaining ancestors use
the [paths to stripped operands](2026-12-14-sole-uniform-address-paths.md#2-how-to-compute-the-sets).
An enclosing mixed name needed
to reach the designated subterm
has low count because its nonstack
argument containing the designated
product has low count. Those names
are active. The choice at each
ancestor takes at most one R.
All low stack indices are within
the fixed ground bounds. This
gives the claim including products
under other high actions.
