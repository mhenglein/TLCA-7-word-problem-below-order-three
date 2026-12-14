# A sufficiently large stack tests equality in a variable

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-marker-route.md) · ordinary proof, first part

Let P have the form

    P x y = x A(x,y),      A=y x V₂ … V_d,      d≥3.

The remaining arguments are arbitrary trees.
A word here is a finite nonempty application
tree over P and one additional free variable H.
Write n_N=P^N P, with powers right combs.

**Theorem.** Given P and any two such words
s,t one can compute N₀ such that for every
N≥N₀,

    s[n_N/H] =βη t[n_N/H]    iff    s =βη t.

There is no termination hypothesis. The
same statement holds for weak conversion
on the words. Consequently the one-variable
and closed word problems reduce effectively
to each other for each of these letters,
uniformly in the letter. This includes the
simultaneous positive tie.

The forward implication is the point. It
strengthens [finite observation reflection](2026-12-14-sole-uniform-marker.md)
for the ground substitution. A finite bound
on projection depth or proof size would be
insufficient in the argument. We will lift
an arbitrary finite common reduct and then
[decode the result](2026-12-14-sole-uniform-decode.md).
The proof gives no decision of the two
problems at an untreated tie.

## 1. A symbolic stack

Use the full value presentation of
[the two-square proof](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself)
and the exact [delayed formulas](2026-12-14-sole-uniform-window.md#1-products-with-a-delayed-layer).
In particular a rigid term is a K, a J
of a rigid term and a value, or a unary
name on a rigid parameter. A value is
a stack or a rigid term with zero or
more prefixes. We extend this syntax
and the operations as follows.

* Besides ordinary stacks n_l allow
  high stacks h_c for c≥0. A prefix on
  h_c gives h_{c+1}. A high stack is
  positive and never has index zero.
  Allow K(l,h_c) for l>0 and Q with
  stack argument h_c. Use the original
  formulas with this stack as right input.
  Thus the name Q with this stack opens
  to J(u,A*(u,h_c)) on parameter u.
* Add a rigid name R_c(v) for each c≥0
  on an arbitrary **value** v. Call this
  a raw term. Use

      h_c · v = σ R_c(v).

  Leave R₀ free. Give R_{c+1}(v) the rule

      R_{c+1}(v) → R_c(A*(h_c,v)).

  Write I(l,t,v) for the layers A*(h_k,−),
  k=t−1,…,l applied in that order, with
  0≤l≤t. Thus the root can go down from
  R_t(v) to R_l(I(l,t,v)).
* All other products use the same rules,
  with the stack on the right possibly
  high. In particular for σ^p u on h_c
  with u rigid use the Q name at p=1.
  At p>1 use J(u,D(u,0,p,h_c)).
  Keep the designated square S on y y
  with positively prefixed nonstack y.

All computations are finite. In the
delayed presentation read products at
positive left ordinary stacks by the
earlier construction, with H_l(v) the
rigid last-layer name when v is a
nonstack. For a high right stack with
nonstack operator use the earlier induction
on prefix counts, with high left stack
multiplication now immediate. A* always
has rigid result since the first product
cannot be n₀ and there are at least
three products. The right sides here
are finite terms. No recursion on rule
openings is involved.

We call an expression **pure** when it
contains no high stacks, including as
indices, and no R. Its reductions are
exactly the old ones. In all terms use
compatible reduction by opening names,
including anywhere within parameters.
Write joinable for having a finite common
reduct. In a reduction from a name one
can move all reductions in its parameter
before the first root opening to the
corresponding copies after that opening.
Indeed every operation on a rigid input
is a fixed context, and a value input
has invariant sort, stack symbol or
prefix count. The same applies at R on
its value parameter.

A raw root remains raw. A nonraw rigid
root is J or opens to J in one step.
When two terms reach a common J, their
actually exposed children reduce to the
corresponding proper subterms of that J.
When a name survives in a common reduct
both names are the same, except for the
possible decreases at R. At R_t(v)
surviving as R_l(w), necessarily l≤t
and I(l,t,v) reduces to w. These facts
follow by the preceding movement of
parameter reductions. In particular
raw and nonraw rigid terms cannot be
joinable. We need no confluence assumption
about the extended presentation.

## 2. Specialization and bounds

For N≥2 define Φ as follows, writing z=Φv.

    h_c       ↦ n_{N+c},
    R_c(v)    ↦ K(N+c,t)          if z=n_t,
              ↦ H_{N+c}(z)       if z is a nonstack.

Map every other constructor literally,
specializing its indices and arguments.
The image of a raw root is rigid. By the
products, Φ commutes literally with
multiplication and A*. For the high
left stack this is exactly the definition,
and for a high right stack the formulas
for a positive stack agree. All remaining
cases follow by the product inductions,
including the unchanged designated square.
Every nonraw opening specializes to the
corresponding actual opening. At R the
two sides need only agree after exposing
the layers. More precisely ΦR_c(v) exposes
the beginning of

    D(–,0,N+c,Φv).

At stack input this is the K opening and
at nonstack input it is the U₀ opening.
After those outermost names are opened
the layers themselves give the same J
syntax. For c>0 the first N layers have
rigid end ΦI(0,c,v). For c=0 the end is
Φv, which need not be rigid.

Let a bound B≥2h+2 be given, with h at
least one and at least all the slot heights.
Use C_B for all terms with ordinary
stack indices, ordinary K coordinates
and ordinary Q indices at most B. There
is **no** bound on offsets of high stacks
or R, prefixes or U,Z,S indices. Subterms
remain in the set.

The following closures will be used.

1. A nonpure root term in C_B exposes
   children still in C_B at a nonraw
   rigid root. The same holds for prefix
   removal and for decreasing a raw index,
   including all the I layers in §1.
2. A pure term in C_B has the same closure
   except at K. Opening K with maximum
   coordinate b uses indices at most b+h+1.

Here a nonpure root term may have an
ordinary J or unary name at the root.
A pure K cannot be that entire term.
For unary openings with no high stack
index apply the old product bounds on
opaque parameters. Q with a high index
uses only that high stack against a rigid
parameter, so adds no large ordinary
indices. For K(l,h_c) the inner assignments
are n_{l−1},h_c. If l>1 both are positive
and all new ordinary indices there are
at most l−1. If l=1 all low numerical
entries come from pure right combs on
the zero variable. They are bounded by h.
The outer layers are the usual ones on
a nonstack. For I the first input is
a high stack. With a zero second input
use the same low comb bound, with other
stack inputs the positive bound, and
with a nonstack the high left clause
and mixed products. These checks use
the low positive mixed estimate through
the positive index from the two-square
proof. Mixed products with a high stack
in place of that positive index add no
ordinary K or positive ordinary Q at all.
For pure K the stated bound is the
original one.

## 3. An intermediate range that cannot be crossed

All matching and projection statements
in §§3–4 are in the **ordinary ground
system** after Φ. Thus any pair with
a common reduct has matching observations
at any finite prescribed projections.
Record the right stack index or a star
for a nonstack at every left choice.
Use the [run alignment test](2026-12-14-sole-uniform-spacing.md#size-convention-and-alignment)
and [the fixed K test](2026-12-14-sole-uniform-turns.md#fixed-k).

**Before the first raw term or pure K.**
From a rigid term of C_B follow the
left walk, including exposed J's in the
openings. Until reaching a raw term or
a pure K all stack observations after Φ
are ≤B or ≥N. At a literal J use the
right subterm. At Q,Z,S take the left
parameter after observing a nonstack.
At U use its d steps to the parameter,
with any numerical slot entry through h
and with last stack, if present, zero.
At K(l,h_c) it takes dl−1 steps to
R_c(n_{l−1}). In its outer layers the
stack bounds are the ordinary ones.
At its inner positive product or zero
assignment use §2. This proves the assertion,
including the intermediate steps, even
when the left walk to the indicated ends
is arbitrarily long.

Every specialized raw term starts a run
with at least N−1 complete blocks, including
a zero at offset d−1 and no zero from d
through d(N−1)−1. The complete block k
has right stack n_k at its last choice.
The same properties with a−1 blocks hold
at an ordinary K(a,b) when a is large.

**A bounded delay.** Put w=d(B+2)−1.
If a proposed long run starts at offset
s≥0 on the walk, its observation at
s+w is B+1. Assume it has at least B+2
complete blocks and N>B+1. Thus by s+w
the walk must reach a raw term or a
pure K. When s has a fixed upper bound
the following two tests are effective.

* At the first raw term use the zero
  test. Once both runs are long compared
  with the bound on s+w they must start
  at exactly the same position.
* At a first pure K use the finite list
  of K's with both indices through B.
  The fixed K test, allowing initial
  shifts through s+w in either direction,
  excludes agreement with all sufficiently
  long proposed runs. For a K reached
  before the proposed start, include its
  finitely many required left derivatives.
  These are fixed, independent of N.

The same proof allows a proposed start
a bounded number of choices **before**
the initial term of C_B. Use the absolute
shift bound for the fixed K test and
the zero test, taking B larger first
if necessary so the required B+1 entry
still lies on the walk. In this case,
if the fixed K test excludes a match,
a raw start at a nonnegative position
cannot align.

**Separation of the intermediate range.**
For this B compute a number L>B and
then a lower bound on N such that no
specialization of a rigid term of C_B
is equal to a K(a,b) with

    L ≤ max(a,b) ≤ L+h+1.

First choose A₀>B large enough for the
two tests with s=0 for K(a,b) at every
a≥A₀. This uses only its first a−1
blocks, with N also taken large. A₀
here is a size bound, unrelated to any
growth offset. If a<A₀ and b≥L, the
positive opening reaches K(b,a−1)
after da−1 left choices. Choose L>A₀
large enough for the two tests also
with s through dA₀ on a run with at
least L−1 blocks. In either case there
would have to be an aligned raw start.
At that position the opposing K is one
of a fixed finite list, since max(a,b)
is at most L+h+1. Increase N once more
to exclude the N−1 blocks at a raw term
against this **new** list by the fixed
K test. This gives the claimed separation.

Finally set B′=L+h+1 and take N>B′+1.
Apply the bounded delay argument with B′
to a proposed run of N−1 blocks at offset
zero. For N large enough the following
holds on C_{B′}.

    A specialized raw term can match
    only a specialized raw term.

In fact the first raw term on the opposing
walk would have to occur at offset zero.
Neither result bounds the total length of
that walk. The first result uses testing
at B before increasing to B′. Testing
immediately at B′ would give no exclusion
of a K inside that larger bound.

## 4. Comparing two raw terms

Now both raw terms are in C_B. We need
a statement independent of **all** the
offsets and prefix counts in those two
terms. Take N larger if needed for the
bounded delay and alignment tests of §3
at all offsets between −d−2 and dB.
Use also the same tests with fixed distance
bounds increased by 2d. This involves
only B and the letter.

### The stack exception at offset zero

First suppose one root is R₀ on a stack.
After specialization the following runs
are compulsory, in addition to the initial
run at zero. This is the stack part of the
[first-operand calculation](2026-12-14-sole-uniform-marker.md#3-the-first-operand).

| Argument | Second start | At that start |
|---|---|---|
| n₀ | dN−2 | T(N), a run of at least N−1 blocks |
| n_l, l>0 | d(N+l)−2 | K(N−1,l−1) |
| h_s | dN−1 | K(N+s,N−1) |

Here l≤B. These offsets differ by bounded
amounts, so equal terms of the displayed
kinds must have matching rows, and identical
l when present. For two high stacks the
next gaps are d(N+s)−1 and d(N+t)−1.
Even unbounded offsets are distinguished.
If s<t the new long start on the shorter
side is earlier and contributes a zero
at d(N+s)−1+d−1, measured from the
second start. When t≥s+2 this lies in the
zero-free part of the other second run.
When t=s+1 use alignment at distance d
between the **third** starts. The case
t<s is symmetric. Thus the stack inputs
must be identical.

Against R_c(v) with c>0, or R₀ on a
nonstack, after dN left choices the
other side reaches the specialization
of a rigid term in C_B. It is I(0,c,v)
in the former case and the stripped
nonstack in the latter. Thus the second
start in the table must align with an
actual raw root on the walk from that
residual by §3. Its offset relative to
the residual is −2, dl−2 or −1. Only
positive l is possible.

We would then have a match of K(N−1,l−1)
with a specialized raw root.

* At l≥3 take d(N−1)−1 left choices.
  On the K side the resulting K(l−1,N−2)
  has a small or nonstack right observation
  since it starts at a zero layer on a
  rigid term. The raw side has observation
  n_{N−2} in its complete block.
* At l=1 the next start of K(N−1,0)
  is at dN−d−2. At l=2 the next start
  of K(N−1,1) is at dN−2. A raw root
  with positive offset or nonstack operand
  is impossible in either case by the
  same residual argument at dN, with
  negative relative start. For R₀ on
  a stack use the table. At l=1 no
  listed gap agrees. At l=2 only the
  zero line agrees. There the match
  would require K(N−2,0) against T(N).
  Its next compulsory zero at d(N−1)−3
  contradicts the N−1 complete blocks
  of T(N).

This excludes all other cases against R₀
on a stack. In particular we have needed
no bound on the size of the actual raw
terms reached by the alignment test.

### All other pairs

Associate a value b to each remaining
R_c(v) by

    b = I(0,c,v)  if c>0,      b = v  otherwise.

It is a nonstack in C_B. Up to opening,
the specialized raw root is the N layers
on Φb. Write b=σ^p u with u rigid.
We will use this precise alternative for
two raw terms whose specializations have
a common reduct W.

* The original terms are identical, or
* their counts p agree and the specializations
  of their rigid u have a common reduct
  which is a proper subterm of W.

If W retains a K, the same K was present
on both sides and identifies both the
offset and the stack input uniquely.
Otherwise enter the N layers on Φb.
When W is J use the actual exposed J.
If it retains U₀, both roots are U₀
and their **parameters** have a common
reduct in the proper parameter of W.
Start at the layers numbered 1 through
N−1 in this case. This omits the first
d choices on both sides. The K and U₀
cases include every possible surviving
root.

In either descent, take the left choices
up to position dN−1 of the original walk.
Every preceding layer is on a rigid end
and gives actual J nodes through its first
product. In the last layer the attachments
down to the first product are also J.
That first product exposes

    J(Φu,D(Φu,0,p,n_{N−1})).

If p=1 the name Q at that product may
survive in the common reduct. In this
case both are that same Q and its parameter
reduct gives the assertion. In all exposed
cases the left child gives the proper
common subreduct of Φu. The right child
distinguishes zero p by a stack, and for
p>0 has a run with N−2 complete blocks
at dp−1. This comes from the positive
stack n_{N−1} in the innermost layer.

For p<q positive, at q=p+1 the two starts
at dp−1 and dq−1 violate alignment by
zeros. At q≥p+2 the first run's zero at
dp−1+d−1 occurs in the outer q−1 layers
on the second side. In these layers both
inputs are nonstacks. Every right observation
is therefore a nonstack, impossible.
The case q<p is symmetric. This proves
the alternative, also when one of the
counts is forced to zero by c>0.

## 5. Lifting the common reduct

**Lemma.** Given B there is a computable
N₀ such that for every N≥N₀ and x,y in
C_B, if Φx and Φy have a common reduct,
then x and y have a common reduct in
the symbolic presentation.

Use the bounds above. Induct on the size
of the common reduct W. Allow more generally
a pair of terms in which every nonpure
member is in C_B and a pure member is
in C_{B′}. When both are pure copy the
original common reduct. Otherwise at
least one term is nonpure.

* At stacks use literal equality since
  N>B′. At positive prefixes the equal
  counts can be removed and restored by
  congruence, using the proper reduct of
  the stripped terms.
* At a raw term the other term must be
  raw by §3, hence both are in C_B.
  Use §4. The identical case is immediate.
  In the alternative apply induction to
  the two rigid terms u, then restore the
  common prefix. Decreasing each original
  raw index to zero gives exactly R₀(b)
  on that side. Thus the recovered reduct
  gives an actual common reduct under R₀.
* At other rigid roots, a surviving name
  must come from the same symbolic name
  on both sides, since low and high
  indices are disjoint. Use induction
  on the parameter subreduct for a unary
  name. For a K there is nothing to prove.
  At a common J use §1 and literal
  commutation at nonraw openings. The
  corresponding symbolic children have
  specialized common reducts strictly
  smaller than W.

For the last step check the induction
invariant. A nonpure member gives children
in C_B by §2. A pure member preserves
C_{B′} except possibly at a K. Such
a K is opposite a nonpure term of C_B,
so its maximum coordinate is <L by §3.
Its children still lie in C_{B′} by §2.
Thus induction is applicable, and the
symbolic openings and the two smaller
common reducts give the desired common
J. This proves the lemma without any
restriction on pure proofs once both
members have become pure.

[Part two](2026-12-14-sole-uniform-decode.md)
decodes the lifted comparison on actual
inputs. It is essential that the initial
symbolic values come from words. An
unprefixed R by itself need not have
a formal word representative.
