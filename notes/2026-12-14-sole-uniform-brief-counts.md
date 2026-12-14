# Counting prefixes for one or two arguments

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-brief-route.md) · ordinary proof, part 1

Use P x y=x A. Here are the cases
for this table.

* **Two.** A=y V W with at least one
  of V,W a nonleaf.
* **One.** A=y V where V is not a
  right comb. Remove leaf operators
  along the right path and write

      V=l₁ (… (l_s (B C)) …)

  where B is a nonleaf. Exclude the
  case B an application of two leaves
  and C a leaf.
* **Comb.** A=y V for V a nonleaf
  right comb ending in two equal
  leaves. Exclude V=x x.

A right comb is a leaf or the product
of a leaf with a right comb. Let
h=height A with leaves at height zero.
Put n_i=P^i P, 0=n₀ and σv=P v.
On syntactic values we have stacks
n_i and nonstacks σ^p u, u rigid
and p≥0. Multiplying by 0 on the
left adds a prefix, with σ n_i=n_{i+1}.
A nonstack operator always gives a
rigid result. A positive stack on a
nonstack gives a single prefix on a
rigid result. The construction of
these products is in [part 2](2026-12-14-sole-uniform-brief-products.md).
Here we specify every positive stack
on a stack and check the necessary
identities of sorts and counts.

## 1. Table

Normally n_i on n_j at i>0 gives

    σ^{τ(i,j)} K(i,j)

for a rigid constant K. Use τ=1
unless indicated.

**Two.** Set τ(1,0)=2 if V is a
right comb.

**One.** Take τ(1,j)=2 at j>0.
Use

    τ(1,0)=s+2+e,

where e is given by the following
cases.

| Condition | e |
|---|---|
| B not a right comb | 0 |
| B a right comb, C not a right comb | 1 |
| Both right combs of heights t,q | τ(t,q) |

Here t>0 and (t,q)≠(1,0). Thus
this is an explicit assignment.

**Comb.** At (1,0) omit the K and
return the **stack** n_{h+1}. Take
τ(1,j)=2 at j>0 with two further
changes to the default assignments.

* When V uses only x take τ(1,1)=3.
  In this case height V≥2.
* When V uses only y take τ(2,0)=2.

## 2. Checking the table

An application never gives 0.
In Two and One a product gives a
stack only at 0 on a stack. Thus
on the two zeros the stack results
are exactly the right combs, with
indices their heights. No noncomb
gives a stack on any assignment.
The exceptional stack product in
Comb requires a separate check.

The required identity on a pair of
stacks is that

    n_{i−1} · A(n_{i−1},n_j)                                 (1)

has exactly the root count and sort
in the table. Evaluate (1) by the
product prescriptions, including the
designated square convention of part 2
which preserves all counts.

In Two the second product of A is
a nonstack since its operator cannot
be 0. Thus i≥2 gives one prefix in
(1). At i=1 and j>0 the operator
of this second product is a nonstack,
so A is rigid. At i=1 and j=0 it
is a stack n_{t+1} if V is a right
comb of height t. In this case its
product has exactly one prefix,
since t=0 and W(0,0)=0 together
would require two leaves. Otherwise
A is rigid. This gives the claimed
counts after adding the outer prefix.

In One, V always has a nonstack
value. Thus A does too. For j>0
it has one prefix, giving (1) the
specified count in every case. At
j=0 and i≥2 the positive operator
on a nonstack suffices. At (1,0)
the count is two plus that of V
on the two zeros. The s outer
operators each add one. The result
of B C has exactly e prefixes by
the three rows.

In Comb consider V on the assignments
a=n_{i−1}, c=n_j. If its last leaf
has positive value, the bottom
multiplies two equal positive
stacks, giving a nonstack, and all
remaining products keep that sort.
If it has value 0, a final run of
at least two zeros makes a positive
stack before any positive operator
is met. That first positive operator
again yields a nonstack since it
acts on a **positive** stack.
Therefore V gives a stack precisely
when all its leaves have value 0,
and its index then is m=height V.

At two zeros (1) now gives n_{h+1}.
If V has a nonstack value and j>0
then A is singly prefixed, and at
j=0 it is a nonstack. This gives
the stated default counts. Suppose
V is a stack with at least one
positive assignment. For V all x
we need i=1,j>0. The result (1)
is σ(n_j · n_m). At j>1 this gives
two prefixes. At j=1 the product
(1,m) has two prefixes because
m>1, giving three in (1). For V all
y we need j=0,i>1. The result (1)
is n_{i−1} · n_{m+1}, with count
two at i=2 and one at larger i.
This verifies the table. At the
excluded V=x x the proposed count
at (1,1) would have to exceed itself
by one.

## 3. Representatives independent of the rules

For a word v use

    H₀(v)=v,   H_{p+1}(v)=H_p(A(n_p,v))

on words, with actual substitution
in A. Then n_p v is convertible to
σH_p(v) by p contractions. These
are finite expressions.

At every ordinary count one use
H_i(n_j) as representative of K(i,j).
At τ(1,j)=2 with j>0 use H_j(V(0,n_j))
in One and Comb. Indeed n₁ n_j
contracts to σ(n_j V(0,n_j)), giving
the two prefixes. At τ(1,0)=2 in
Two with V a comb of height t use
H_{t+1}(W(0,0)). At τ(1,0) in One
take the following according to
the three rows.

1. The actual word B(0,0) C(0,0).
2. H_t(C(0,0)) with t=height B.
3. The already specified representative
   for K(t,q).

The counts in this last calculation
come by stripping s+2 literal prefixes
after the initial contraction and
then using the stated stack identities.
Every comb on two zeros is a literal
stack word.

In Comb at V all x and (1,1) use
the representative for K(1,m).
At V all y and (2,0) use that for
K(1,m+1). These follow directly by
the two explicit calculations in
§2, on words. The exceptional product
(1,0) is realized by the root
contraction itself.

This establishes realization up to
weak conversion before assigning any
equation to the constants. For the
[decision](2026-12-14-sole-uniform-brief.md)
we still need exactness in both
directions and an effective finite
bound on the equations.
