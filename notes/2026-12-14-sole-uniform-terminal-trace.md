# Following the first x before a high action

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-terminal-route.md) · ordinary proof, part 1

Use the [first-return system](2026-12-14-sole-uniform-exits-system.md)
at d≥3 with

    V₂=x,      V₁ a nonleaf containing x.

In the ground pass keep all unary
rules, with just the two ground
families restricted. In the unary
pass retain the fixed finite ground
restriction, and restrict just the
two unary families. In either case
all sufficiently low rules of those
families must be active. They may
also all be active. We use no
positive tie hypothesis.

Fix any b≥1. Use 0≤j≤b. In
the unary pass allow mixed U,C
rules on stack indices through
at least b+h+1. For an exclusion
we may enlarge this bound first,
since it only adds equations.
Keep the same ground rules and
the same two unary ceilings.
All new mixed calls are within
the enlarged stack bound or use
only the low stack indices of
the ground templates. Write
a for either n_g in the ground pass
or σ^g u in the unary pass with
u arbitrary rigid. Take g and both
varying ceilings sufficiently large
relative to b and A. The estimates
below are effective and uniform in u.
Write

    T_j = V₁*(a,n_j),
    W_j = stripped result of n_j acting on T_j.

Here and below the designated
squares in A use the usual rules.
For j>0 the term T_j is a nonstack.
At j=0 exclude for now V₁=y^s x,
using right nested powers.

**Claim.** The W_j for these indices
are pairwise inequivalent. The proof
uses the path to the first x from
the left in V₁. Even on a term with
many occurrences, equality forces
this particular path to agree.

## 1. The path

Evaluate a subtree on a,n_j.
Call a result high if it is a
stack or prefix on the indicated
base with level ≥g. These results
are exactly x and, at j=0, chains
of y operators on x. Indeed only
a zero operator can add to such
a level, and cannot itself be the
result of a product. All other
subtrees containing x give a
nonstack of count through h+1.
In a subtree without x the stacks
are through b+h and all prefix
counts through h+1. Its evaluation
is independent of g and u. It is
a stack precisely for the leaf y
if j>0, or for a right comb if j=0.

An endpoint is one of the following.

* A high stack or high prefix on
  an actual right child before
  stripping.
* The stripped result of a high
  operator acting on an operand.
  This includes a designated square.
* A free high K(1,t) or U_{0,t}
  at a positive low stack acting
  on a high operand of level t.

In the second case a free high
operator product is itself the
endpoint. In the unary case all
the free high names used here have
argument u.

Begin at W_j. If j>0 take dj left
steps to the stripped T_j. Indeed
the positive stack acted on a
nonstack of low count. If j=0
start there directly. In either
case use the following instructions
at a stripped result with x which
was not high. Write its subtree
as M N.

1. If M contains x and gave a high
   result, stop here at its product.
   If M contains x and did not,
   take L to its stripped result
   and continue in M.
2. Otherwise N contains x. If M
   gave n₀, simply continue in N
   since this product only added
   a prefix. If it gave n_s with
   s>0 and N was not high, use ds
   left steps to the stripped N.
3. If M gave n_s with s>0 and N
   was high, stop at the free name
   in the third case above if
   present. Otherwise take ds−1
   left steps to the stripped
   product with high operator
   and stop.
4. In the remaining case M gave
   a nonstack σ^p v. Take R. If
   p=0 the right child is N itself
   as evaluated. Stop on a high
   value, otherwise strip and
   continue. For p>0 take dp left
   steps in the delay to the stripped
   N if it was not high. For high
   N take dp−1 to the stripped
   product with high operator and
   stop.

These paths follow actual J choices.
In step 1 a low nonstack operator
is the left child after stripping,
including at active C or S. In
steps 2–4 each layer with nonstack
second input gives d left choices
to its stripped input. In the case
of a final high nonstack, its first
product uses that operator and is
reached in d−1. With a high stack
as second input, the first product
has one prefix and the second
has rigid result with that stripped
first product as its left child.
Thus the same d−1 formula holds.
These are also the paths in
K(s,t) for s,t positive, after
s−1 outer layers. A high unary
product at the endpoint may be
free. No such product must be
opened before that endpoint.
In particular all U and C needed
to reach a non-high argument use
only low counts. This justifies
the instructions for both passes.

There are at most h+1 right choices
and the whole path length is at most

    m₀ = (h+3)(d(b+h+2)+2).

The initial step group and each
subtree visited cost at most one
factor d(b+h+2)+2. The same bounds
hold from every intermediate
position for the remaining path.
A position where the next choice
is R will be called a right turn.
Its left child is a fixed stripped
term from a subtree of y's. Every
L in the path leads to a rigid
position which can still reach
the chosen endpoint.

## 2. The counts separate j

On the syntactic path in V₁ to the
first x, the right choices with
operator an expression made of y's
are the only candidates for a right
turn. For j>0 exactly the nonleaf
such operators give a right turn.
At j=0 these lose every nonleaf
right comb and no others. Any early
stop at a high value or its product
skips only a chain of single y
operators on x in the relevant
subtree.

For positive j the number of
initial L choices up to the first
right turn or the end is strictly
increasing in j. It starts with dj.
A step into a left subtree containing
x contributes one unless the operator
is already high, in which case we
stop. Each leaf y operator before
the first turn gives dj, or dj−1
on a final high operand. That last
number is replaced by zero for a
free name, possible only at j=1.
Thus each additional contribution
is nondecreasing.

If zero has the same number of
right turns as the positive indices,
all y-only operators before the first
turn are leaves. They now contribute
zero. Going into a left subtree still
costs at most one, and stopping early
can only reduce the initial count.
There is no initial dj. Thus the
zero count is strictly smaller.
In particular the ordered pair of
the total number of R and the initial
number of L distinguishes every j.

It remains to prove that equal terms
have the same path. We do this
[by comparing positions](2026-12-14-sole-uniform-terminal-read.md)
using the two different observations
in the two passes.
