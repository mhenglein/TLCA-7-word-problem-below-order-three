# The two remaining lists of two leaves

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-leaves-route.md) · ordinary proof

We decide closed βη comparison on the
single letter

    P x y=x A(x,y),     A(x,y)=y y w,      w=x or y.

Use [C121](../research/claims/C121.md).
Put Ω=(P P) P. It contracts to P Ω,
so the prefix σ fixes Ω. Write n_i=P^i P.
The main problem is to give a product
on **all** arguments satisfying

    Ω · v ≈ Ω · A(Ω,v).                                    (1)

In particular one cannot simply keep
all products with operator Ω free.
We use an auxiliary decidable equality
≈ and recognize the relevant images.
The [earlier periodic-prefix argument](2026-12-14-sole-uniform-periodic.md)
used several phases. Here there is
just one. A phase difference cannot
exclude any cycle.

## 1. Auxiliary terms and equalities

The values are n_j, Ω and ordinary
nonstacks σ^p r with r rigid and p≥0.
As before σ n_j=n_{j+1}. Rigid terms
are built from J(r,v) (application),
constants E and T_j for j>0 (E is a
single constant), and unary symbols

    L_p(r)    for p≥0,        S_p(r)    for p>0.

Set S₀(r)=J(r,r). For the finite
comparison implement L_p(r) by
J(r,ρ_p), where the distinct extra
stack symbols ρ_p differ from all n_j
and Ω. They occur only in this
position. Word representatives of
these constructors are

    E              Ω Ω
    T_j            A(n_{j−1},n_j)
    L_p(r)         Ω (P^p r)
    S_p(r)         (P^p r) (P^p r).

Here and throughout a word on the
right uses the representatives of
the values. No separate word for ρ_p
is required. A rule using these
constructors preserves well-formed
representatives in the forward direction.

Write W(a,v)=a if w=x and v if w=y.
For a rigid second argument v set

    H_a(v)=J(J(v,v),W(a,v)).

Thus H is the evaluation of A at
a rigid second argument. Use the
following finite expressions.

* K_j for j>0 starts at T_j and
  applies H_{n_i} for i=j−2,…,0
  in decreasing order. In particular
  K₁=T₁. On words n_j n_j reduces
  to σ K_j up to the indicated
  representatives. Indeed expand
  (P a) b → a A(a,b) j times.
* D₀(r)=r. For p>0 start D_p(r) at

      J(S_p(r), W(σ^{p−1}r,σ^p r))

  and apply H_{σ^i r} for i=p−2,…,0
  in decreasing order. Thus S_p(r)
  represents a word reducing to the
  representative of J(r,D_p(r)) by
  the same p contractions. The
  innermost layer uses the actual
  square S_p(r) again.

The equations on these terms are
oriented as follows.

    S_p(r) → J(r,D_p(r))       p>0
    E      → L₀(J(E,Ω)).

For w=y use

    T_j → J(K_j,T_j).

For w=x use

    T₁ → J(K₁,σ H_{n₀}(K₁))
    T_j → J(K_j,J(K_{j−1},H_{K_{j−1}}(K_j)))   j>1.

They hold on words. At E use Ω=P Ω
to get Ω Ω ≡ Ω A(Ω,Ω)=Ω ((Ω Ω) Ω).
At T_j use n_j n_j ≡ P K_j.
For w=y the resulting argument is
A(K_j,n_j)=A(n_{j−1},n_j) on words.
For w=x it is A(K_j,n_{j−1}). If
j=1 this is n₁ K₁, giving σ H_{n₀}(K₁).
Otherwise use n_{j−1} n_{j−1} ≡ P K_{j−1}
and the rigid H formula.

These rules give ≈, with common
reducts as usual by parallel reduction.
It preserves value sorts, counts
and stack labels. At a rigid root
take the literal J exposure, including
the tag presentation for L. The two
children are determined up to ≈,
even at a surviving S with congruent
parameters. Conversely equal pairs
of children imply equality of the
parents. Write left for this left
projection.

Auxiliary equality is decidable.
Close the symbols of two terms
under the rules. T indices only
decrease or stay fixed. No S rule
adds any other positive S index.
Only the tag ρ₀ need be added to
the given tags. The remaining labels
in the finitely many templates and
the input terms form a finite set.
All forward reductions stay there.
Apply the [finite comparison](2026-12-14-sole-uniform-projection.md)
with S the only active unary names.
A forward reduct cannot lose the J
immediately above a tag while leaving
the tag. Thus a common reduct also
witnesses equality of the word
representatives.

## 2. Looking for a predecessor

For rigid r and p≥0 put

    M_p(r) = J(S_p(r), W(Ω,σ^p r)).

We want Ω applied to M_p(r) to give
the same answer as Ω applied to
σ^p r. First show that given a rigid
s the candidates

    s ≈ M_p(r)                                             (2)

are decidable, with a unique p
and unique class of r if present.
Use two left choices from s to
recover r. Both choices exist by
§1, including at tags. In the y case
the right child must have exactly p
ordinary prefixes. In the x case
the right child must be Ω. The right
child of the first left choice must
then equal D_p(r). For p>0, at the
first p positions down this D using
**two** left choices per position,
the right children are successively

    r, σ r, …, σ^{p−1} r,

and the next position is r. This
uses the S_p opening in the last
pair of left choices, also when p=1.
Hence p≤1 plus the maximum prefix
count in s and all its reachable
templates. Every projection stays
within this finite bound, which is
computable by §1. Include p=0 and
use the auxiliary comparison for (2)
on each candidate.

### Excluding two counts in the x case

If D_p(r)≈D_q(r) with 0≤p<q,
project left 2p times. We would have
a return from r to r after 2(q−p)
left choices, with a nonstack right
child at each of these even positions,
beginning with σ^p r.

Every left path from a finite rigid
term descends in syntax until it
reaches a constant. At S and L the
very next child is the parameter.
The eventual literal cycles are

* E followed by J(E,Ω) and then E,
* T_j followed by the left path
  through K_j back to T_j, length
  2j−1, including the loop at j=1.

At E and J(E,Ω) the right children
are ρ₀ and Ω. This excludes the
first alternative, since the observed
even positions must repeat forever
by invariance. For j>1 the odd
cycle length means the even positions
visit every point of the cycle. At
K_j the right child is n₀. This
excludes every j>1. For j=1 an
eventual even position returning
to the class of r shows r≈T₁.
Its right child σ H_{n₀}(K₁) forces
p=1 and H_{n₀}(K₁)≈T₁. The former
has right child n₀ and the latter
has a prefixed nonstack there.
This is impossible. It proves
uniqueness, including the test
against p=0.

## 3. Applying Ω to a rigid value

Define F(s) on rigid s by the following
loop. Test (2) each time.

* With no candidate, or with p=0
  and r≈s, return L₀(s).
* With p>0 return L_p(r).
* Otherwise p=0. Replace s by r
  and continue.

Whenever continuing we may choose
any representative of r. For a
specific terminating implementation
in the x case take the two actual
left choices of §2. A continuing
step follows two left choices, so
an infinite sequence would enter
one of the cycles there. On the
T cycles no right child is Ω.
At E the tag prevents (2).
At J(E,Ω) the left child E cannot
equal any S_p(r), since its tag
differs from the ordinary right
child of that S, also for p=0.
Thus this loop terminates.

In the y case at a continuing step
take the **actual right child** as
r, which then has no prefixes.
This is a proper subterm at a
literal J. At T_j it is T_j itself,
so the stop for r≈s applies. At E
and L it is a tag. The remaining
case S_q(u), q>0, cannot continue.
Indeed a match with M₀ would require

    u ≈ J(D_q(u),D_q(u)).

The left path through D_q(u) returns
to u in 2q choices. On it the term
J(S_q(u),σ^q u) has a positive
ordinary prefix count on the right.
The displayed equality would therefore
give arbitrarily late such observations.
In the y case every right child on a
T cycle is rigid and those on the E
cycle are tags or Ω. This proves the
exclusion and termination.

All branches are determined on ≈
classes. Consequently the computed
answer class is invariant. More
explicitly two executions starting
at equal classes make the same stop
or the same change of class and
give equal results by induction on
one terminating run. Induction on
the run also proves that F(s)
represents Ω applied to s. A trim
uses the word identity (1) with
the actual word σ^p r. Its A value
is represented directly by M_p(r).
From the definition and uniqueness
in §2,

    F(M₀(r)) ≈ F(r),
    F(M_p(r)) ≈ L_p(r)         p>0.

At the immediate p=0 stop the first
identity uses invariance of F on
equal classes. We also have

    F(J(E,Ω)) ≈ L₀(J(E,Ω)) ≈ E.

The no-candidate check for J(E,Ω)
in the x case was given above.
In the y case the right child Ω
is not an ordinary nonstack.

## 4. Every product

We can now define all products
without any search beyond §3.
First give a finite table B(a,v)
for the layer A(a,v), defined
before multiplication.

    v=Ω           J(E,W(a,Ω))
    v=σ^p r       J(S_p(r),W(a,σ^p r))

For w=y use additionally

    B(a,n₀)=Ω,          B(a,n_j)=T_j     (j>0).

For w=x use

    B(n₀,n₀)=Ω,
    B(a,n₀)=σ B(n₀,a)                   (a other than n₀),
    B(a,n_j)=J(K_j,B(K_j,a))            (j>0).

The recursion is finite. With a
positive right stack the next first
argument is rigid. With that first
argument and a stack on the right
at most one further call gives a
nonstack on the right. With an
initial zero on the right at most
one call leads to these cases.
The table represents A on words.
For x at zero use n₁ a ≡ P A(P,a).
At positive j use n_j n_j ≡ P K_j
and contract once. At the two zeros
use the word Ω itself. The other
entries follow immediately from
the representatives.

Use the notation

    I(a₀,…,a_{p−1} ; v)
       = B(a₀,B(a₁,…,B(a_{p−1},v)…))

with empty list returning v. Set

    n_j · v     = σ I(n₀,…,n_{j−1} ; v),
    σ^p r · v   = J(r,I(r,…,σ^{p−1} r ; v)),

including p=0 with empty list.
These products represent application
by the prefix expansion. In particular

    n₁ · n₀       = Ω,
    n_j · n_j     ≈ σ K_j                      (j>0),
    σ^p r · σ^p r ≈ S_p(r)                      (p≥0).

For the second equality the innermost
B(n_{j−1},n_j) is T_j or precisely its
opening, by the table and the T rules.
All further layers use H on rigid
arguments. For the third equality
the list on the right of the outer
J is D_p(r), including p=0.

Complete the products by

    Ω · Ω        = E,
    Ω · σ⁰r      = F(r),
    Ω · σ^p r    = L_p(r)               (p>0),
    Ω · n_j      = Ω · B(Ω,n_j).

In the last line the right operand
of the new call is Ω or an ordinary
nonstack, so the product is already
defined. For that line use (1) on
words. The other lines use §3 and
the stated representatives.

## 5. The two directions

All products preserve ≈ in both
arguments. The table tests only
invariant sorts, indices and counts,
its expressions use congruence, and
F is invariant by §3. We verify
that B(a,v) agrees with evaluation
of A by these actual products.

* For v=Ω or an ordinary nonstack
  use the square formulas followed
  by rigid application.
* For v=n₀ the square is n₁.
  Apply it to w using the first
  product formula, with σΩ=Ω.
* For v=n_j, j>0, use the square
  σ K_j. Applying this to w gives
  J(K_j,B(K_j,w)), with w evaluated
  at a,v. In the x case this is
  the table. In the y case it is
  the opening of T_j.

Consequently (1) holds up to ≈
for ordinary arguments by §3, for
Ω by F(J(E,Ω))≈E and for stacks
by the last product clause. Every
other instance of

    (σa) · v ≈ a · B(a,v)

is the literal identity of the two
lists, valid also at their empty
ends. Thus the interpretation respects
the weak letter step. Conversely each
operation on representatives performs
application up to word equality, and
≈ implies word equality by §1.
Evaluation followed by the finite
comparison therefore decides both
signs of closed βη conversion, also
for two divergent inputs.

This treats exactly the two leaves
in the second slot after a first y.
See the [combined result](2026-12-14-sole-uniform-leaves.md)
for longer lists.
