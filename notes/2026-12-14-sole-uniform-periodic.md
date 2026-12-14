# Reading a periodic prefix at one argument

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · [route](2026-12-14-sole-uniform-periodic-route.md) · ordinary argument for review

Consider the case left out of [the one-position argument](2026-12-14-sole-uniform-one.md),

    P x y = x A(x,y),        A = y V,
    V = l₁ (… (l_m ((α β) w)) …),

where m≥0 and l_i,α,β,w are leaves x,y, with α≠β.
We give a uniform decision for full βη equality of two
closed P-trees. By [C121](../research/claims/C121.md) the test
is weak joinability, and cancellation of a common single P
prefix is valid. Write ≡ for equality on words. Put

    T=(P P) P,     N=m+2,     ω_i represented by P^i T
                                         (i modulo N).

A weak step at T gives P^N T. Thus the necessary product
equation at a stream is

    ω_{i+1} · v  ≈  ω_i · A(ω_i,v).                      (1)

Here ≈ is a decidable auxiliary congruence to be constructed.
It need not contain every equality between representatives
of its *arbitrary* values. The requirements are that all
its equations hold on representatives, that products realize
application, and that the letter equation holds modulo ≈
for all products. These properties prove both directions
for the evaluated inputs.

## 1. Ordinary products and a decidable auxiliary comparison

Retain stacks, prefixed rigid terms, J and the ordinary
Q,Z rules from [§1 at d=1](2026-12-14-sole-uniform-one.md#1-mixed-products-and-the-unary-argument).
A stream is a further disjoint sort, with σ ω_i=ω_{i+1}.
Call a rigid or prefixed rigid value ordinary. A rigid
operator r on **any** operand v gives J(r,v). All ordinary
mixed calculations with stacks and all products of two
ordinary values work without using streams as operators,
even if a rigid argument contains streams internally.
They commute with substitution of rigid parameters and
respect equations on those parameters.

Use free rigid constructors on rigid arguments

    L_i(r),        B_{i,k}(r)     (k>0),

represented respectively by ω_i r and ω_i (P^k r) on
representatives. These constructors have **no equations**
at their roots. Introduce ground rigid constants E_{i,h}
representing ω_i ω_h. For α=x introduce G_{i,j} at every
stack index j≥0 representing ω_i S_j. For α=y introduce
only G_{i,0} when w=y. All other such products are computed
later. The only K rules retained here will be ordinary
rules with no streams, E,G,L,B. We specify them in §6.
Use ≈ for finite congruence under all the ground and
ordinary unary rules.

Here is how to construct the ground equations for E,G.
A raw stream application on an ordinary value σᵏr uses
L_i(r) at k=0, B_{i,k}(r) otherwise. On another stream use
the symbol E, on an available stack use G. A raw calculation
below does not require (1).

* Open E_{i+1,h} to L_i(L_h(V(ω_i,ω_h))). Compute V by
  the raw convention. Its core (α β) w gives
  J(E_{i,h},ω_z) for α=x or J(E_{h,i},ω_z) for α=y,
  with z the phase of w. The successive l operators give
  L's. Thus the rule is finite, with a single distinct
  E in the opening.
* At α=x open G_{i+1,j} to raw application of ω_i to
  n_j · V(ω_i,n_j). The core is J(G_{i,j},z) with
  z=ω_i or n_j as w specifies. Each x uses the raw
  convention, each y uses the left stack product on
  an ordinary argument. The final n_j supplies a
  prefix, so the opening is rooted at B.
* At α=y,w=y,j=0 the same formula starts from the core
  G_{i+1,0}. Indeed n₀ · ω_i=ω_{i+1}. The surrounding y
  operators only add prefixes and x uses the raw convention.
  Again the root is B.

These are equations on words since applying P to ω_i
gives ω_{i+1} and contracting the resulting binary letter
gives (1) on representatives. Only the explicit raw
representatives and the ordinary products are needed.

### Finite comparison

All ground rules open to J,L or B. The parallel argument
still gives common finite reducts. At exposed J take
both child projections. At exposed L or B require the
exact label, including every index, and project to its
parameter. Call the left projection at J and the
parameter projection at L,B the principal projection π.
It preserves equality. If a common reduct retains a
ground root, the two initial terms must already be that
ground literal. Retained Q,Z roots require their own
parameter comparison as before. Streams match literally.

Use the [finite comparison](2026-12-14-sole-uniform-finite.md)
including its construction of all candidate tables. In
each call take the closure of the input ground constants
under their rules. E and each needed column of G stay in
finite sets, K closure is finite by §6. The ordinary
Q,Z indices remain bounded as in the one-position proof
because R=0. Extra rules can be discarded by the
common-reduct induction. Include ground definitions
and all rigid subterms in the bases, with L,B applications
as bases when present. The bases are closed under π.

A frame is still an ordinary rigid subcontext of a Q,Z
definition or one of those unary symbols. No L,B or
stream is created inside a frame. For lengths of frames
use the same left choices. At bases use π, also when
this goes from L,B to their argument. The formal-hole
and annotation proofs go through. In particular the
periodicity argument projects into a base and stays in
bases even when crossing an L or B. The closure checks
now include all identical ground literals, the Q,Z rule,
the two-child J rule and the implication from related
parameters to exposed equal L or B labels on them.
The new tests use only fixed bases and their parameter
subterms. They are finite, necessary by congruence and
sufficient by induction on a common reduct. Streams are
tested directly as another literal sort. Thus ≈ on given
finite values is decidable.

## 2. Principal paths

Call a term marked when it contains a stream, L,B,E or G.
Marking is invariant under ≈. Ordinary unary equations
preserve the argument and introduce none of these symbols.
The ground K rules in the auxiliary comparison are unmarked
and E,G rules preserve marking. At a principal projection
from an unmarked term the result is unmarked.

On marked rigid terms iterate π, recording J or the
actual L,B label at exposure. A path either becomes
unmarked or reaches a ground E or G, since all ordinary
principal choices descend through syntax until a ground
root. Along a path that stays marked there are the
following eventual possibilities.

* From E_{i+1,h} the next E is E_{i,h} or E_{h,i}.
  In the latter case two transitions decrease both phase
  indices by one. All phases occur on L labels and
  each transition includes a J.
* For α=x the path from G_{i+1,j} reaches G_{i,j} by
  the outer B_i and a finite path through the chain
  and core. At every stack application on an ordinary
  argument the H layers lead to the stripped argument.
  There is a J at the core. Again all phases occur.
* At α=y,w=y the G_{i+1,0} rule returns to itself
  using only L,B, including at least one B, and no J.

Consequently a nonempty cycle **of classes** on a marked
principal path must use all phases whenever it has a J.
The same holds with no J except possibly for a cycle
with a B at α=y,w=y. Indeed equality preserves the
entire projected label sequence, so a return would
repeat that finite segment indefinitely. In particular
there is no marked cycle consisting solely of L's at one
phase. There is no marked cycle consisting solely of J's.

For rigid r put λ(r) equal to the number of initial J
steps while marked, stopping when unmarked or at L,B.
It is finite, computable and invariant. A marked J(r,v)
has λ equal to 1+λ(r). L,B always give zero.

## 3. A computable trimming operation

Use ≈ throughout. The test will compare *classes*, using
any representatives. For rigid r,q define T^r_{a,b}(q)
for 0≤a≤b by applying A(σʲr,−) for j=b−1 down to a,
in that order. At a=b this is q. It adds b−a J steps
on the principal path, each with rigid right child.
Put

    Y^r_k(q) = J(r,T^r_{0,k}(q)).

It represents σᵏr applied to q by the product formula.
Write W_i(s) for the operation being defined on a rigid
s. Put H_{i,0}(r)=W_i(r), H_{i,k}(r)=B_{i,k}(r) for k>0.
Here H with two indices concerns a stream, distinct from
the earlier operation H_j for a left stack.

For a fixed parameter r define raw values C_{i,k}(r)
intended for V(ω_i,σᵏr). Let z be ω_i if w=x and σᵏr if
w=y. Use the indicated core, then apply the m operators
from the inside out, using L_i for x and Y^r_k for y.

    α=x:  J(H_{i,k}(r), z)
    α=y:  J(J(r,D_k), z)

For α=y take D₀=ω_i and

    D_{k+1}=T^r_{0,k}(L_i(barC_{i,k}(r))).

The bar means exchange x,y everywhere in V when forming
the raw value, so this uses the first core and exchanged
outer operators and final leaf. The T operation always
uses the original A. Put

    U_{i,k}(r)=T^r_{0,k}(C_{i,k}(r)).

Every core and every value after applying a chain suffix
is marked and rigid. For C the value of λ is

* zero for outer x,
* 1+λ(r) for outer y,
* 1 for a bare x y core,
* 2+λ(r) for a bare y x core.

Hence λ(U)=k+λ(C), with λ(C) independent of k.
This determines at most one candidate k in the test
below. No search through unbounded k is needed.

Define W_i(s) by induction on λ(s). If s exposes
J(r,u) with u≈U_{i,k}(r), return H_{i+1,k}(r).
Otherwise return L_i(s). The test can first require
s marked, u rigid and marked. A successful branch has
λ(r)<λ(s), so after computing the candidate k all calls
in constructing U and the result are already defined.
The test is invariant since sorts, marking, labels and
children are invariant up to ≈ and ordinary products
respect ≈. Every W_i(s) has an L or B root with parameter
π^a s for some a≥0 through an initial sequence of J
choices, up to equality.

**Representatives.** The same induction proves that W_i(s)
represents ω_i applied to s. In forming U for a potential
trim only W_i(r) on a smaller argument is needed. The
raw formulas are valid on words regardless of any later
test of the stream law. For the second core, applying
σ^{k+1}r to ω_i gives after one step σᵏr applied to
A(σᵏr,ω_i), represented by L_i(barC_{i,k}(r)).
The result is J(r,D_{k+1}). At k=0 the corresponding
product with ω_i is simply J(r,ω_i). Thus C represents
V(ω_i,σᵏr) in both cases, and J(r,U_{i,k}(r)) represents
A(ω_i,σᵏr). A trim now uses the word identity behind
(1), and the answer realizes application. This argument
does not yet say that the *computed* V equals C under ≈.

## 4. Why the raw chain works

Fix i,k,r. By a suffix value we mean the raw core followed
by zero or more innermost chain operators. We claim

    W_i(q) = L_i(q)

for every proper suffix value q of C (with fewer than m
operators), and, when α=y, **every** suffix value of barC
including the whole. Thus none of the raw L_i applications
inside C or the additional L_i on barC needs a trim.

For k>0 a principal path from any suffix value reaches r
using only phase i and J, with at least one J. A Y operator
projects directly to r. Otherwise descend through L_i
to the core. Its x y version reaches B_{i,k}(r), and the
y x version reaches J(r,D_k). These observations also
apply to positive indices other than k.

A suffix with outer L cannot trim. Consider next a suffix
q=Y^r_k(t), possible only if m≥1. It would require

    T^r_{0,k}(t) ≈ T^r_{0,h}(C_{i,h}(r))

for some h≥0. The unbarred C on the right always uses
the original letter.

* If k=h, project left k times and compare t with the
  full C. Peel common L labels by parameter projection
  and common Y operators by right then k left projections.
  Unequal outer L and Y cannot match. The shorter side
  reaches a core first. A core cannot equal L or Y.
  To equal Y the core must have a rigid right child,
  requiring k=0 and the effective last leaf y. Its
  left child would have to equal r. For J(r,ω_i)
  this is a marked J cycle. For W_i(r) it implies
  that r exposes L or B, hence W_i(r)=L_i(r), giving
  a cycle using just one L phase. Both are impossible.
* If k>h, project h times to compare T^r_{h,k}(t) to
  C_{i,h}(r). The latter must have outer Y because it
  has a chain and cannot have outer L. Left projection
  identifies r with T^r_{h+1,k}(t). The path through
  t at positive k then gives a marked cycle with J
  and at most phase i.
* If k<h the comparison gives t≈T^r_{k,h}(C_{i,h}(r)).
  A leading L is impossible. A leading Y would give
  the same forbidden cycle through the positive-h C
  by left projection. If t is a core, the right child
  on the other side is rigid, requiring k=0 and effective
  last leaf y. At a y x core its left child J(r,ω_i)
  cannot match T^r_{1,h}(C_{i,h}(r)), which starts at
  L or a J with rigid right child, since m≥1.
  At an x y core the left W_i(r) forces h=1 and
  C_{i,h}(r)=L_i(v). Then v≈π^a r after initial J
  choices, but v is a positive-h suffix leading to r
  by a path containing J with phase i only. Again
  the cycle is impossible.

Finally let q itself be a core. Its right child must be
rigid for a trim, so k=0 and the effective last leaf is y.
Write q=J(o,r). A trim would imply

    r ≈ T^o_{0,h}(C_{i,h}(o)).

The right side reaches o using at least one J and at most
phase i. For h>0 this was noted above. For h=0 it follows
from the leading chain or the y x core directly, and in
the x y case of the original letter we have o=W_i(r),
so W_i(o)=L_i(o).

If o=J(r,ω_i) this gives a forbidden cycle through J.
Otherwise o=W_i(r) exposes a label with phase θ leading
to π^a r after a initial J choices from r. The path from
r to o just obtained passes through π^a r because o is
not J. Thus a nonempty cycle uses at most phases i,θ.
This case occurs only in a proper x y suffix of the
original letter, or in the exchanged x y core when the
original has α=y,w=x. In neither case is the special
G cycle without J available. For m≥1 there are more
than two phases, a contradiction. At m=0 only the
exchanged case occurs, and the original y x core gives
a path from r to o entirely through J. Then the cycle
uses only θ, again impossible. This proves the claim.

## 5. All products involving a stream

Take the products of ω_i with an ordinary σᵏr to be
H_{i,k}(r), with streams to be E, and with stacks to be
G where specified. Take n₀ · ω_i=ω_{i+1}. For an ordinary
operator on ω_i compute by its prefix count, using

    (σa) · ω_i = a · A(a,ω_i).

Indeed the only possible ordinary operator on a stream
inside V is the bottom x y with operator a of lower count.
The other bottom gives a stream applied to an ordinary
value. Either result is rigid. The rest of the core and
the chain use only rigid operators, ordinary products,
or streams applied to ordinary values. A(a,ω_i) is rigid,
so the final product has two ordinary inputs. The cases
respect ≈ and application on words by the preceding
representative arguments.

In computing V(ω_i,σᵏr) these actual products now give
C_{i,k}(r) up to ≈. For α=x the first core product has
the prescribed H value. For α=y at k>0 the first product
uses A(σ^{k−1}r,ω_i). Its V uses exactly the exchanged
tree on ω_i,σ^{k−1}r. The core there has orientation x y.
By §4 the exchanged calculation agrees with barC and
the next stream application agrees with L_i. This gives
D_k as specified. Each subsequent application in the
original chain is correct by §4 or the formula for Y.
Thus A(ω_i,σᵏr)=J(r,U_{i,k}(r)) up to ≈. The defining
trim of W_i verifies (1) at every ordinary argument.

At two streams use the E rule. The J of the core has
nonrigid right child, so it never trims. Every later
raw L is applied to it or to a value with root L, again
without trimming. At G with α=x the core also has
nonrigid right child. A stack applied to an ordinary
value adds at least one prefix to a rigid result after
stripping any initial prefixes at a positive stack.
At zero it simply adds a prefix. Thus any rigid input
of a stream application in this chain is the core
or rooted at L,B. Again the raw rule is exact. At
G with α=y,w=y the core is itself G_{i+1,0}, exposing
B. These checks verify (1) for each G rule.

For all remaining mixed stack and stream products work up
the stack index j. First compute n_j · ω_i for j>0 by

    n_{j−1} · A(n_{j−1},ω_i).

The bottom product between the two inputs in V uses an
already computed order at j−1. Its result is a stream or
ordinary. If a stream, applying it to w again uses only
the lower index or E. If ordinary, the product on w is
rigid. Each further product has an ordinary operand and
the last stream application in A is rigid. Thus the last
left stack product is an ordinary mixed calculation,
and the result is a single prefix on a rigid term.

For α=y compute any missing ω_{i+1} · n_j by (1).
At j=0,w=x the core uses E_{i+1,i}. At j>0 the
bottom n_j · ω_i was just computed and its prefixed
ordinary result can be applied to w. The remaining
chain and stream product now work on ordinary values.
This is a terminating order including at zero. The
representative equations and (1) hold by construction.

## 6. Stack pairs and the decision

The stack table is independent of any representative
chosen inside a rigid value. Use n₁ · n₀=ω₀. At every
other pair i>0,j≥0 the core of V on n_{i−1},n_j uses
a single subsequent pair of positive first coordinate.
Continue with this pair, stopping at (1,0). In the
following table write F_i for (i,0), E_j for (1,j)
with a **single** subscript, to distinguish it from
the two-stream ground symbol E_{i,h}.

| current pair | α=x | α=y |
|---|---|---|
| i≥2,j>0 | (i−1,j) | (j,i−1) |
| F_i, i≥2 | F_{i−1} | (i,i−1) if w=x, F_i if w=y |
| E_j, j>0 | F_{j+1} if w=x, (j+1,j) if w=y | F_j |

Indeed a zero bottom operator supplies a stack of
positive index to be applied to w. Otherwise the
first product is already at the indicated pair. It
will be applied to w as a stream or ordinary value.

Each forward trajectory is finite up to repetition.
At α=x the positive first coordinate decreases to E
while the second stays fixed. F decreases to (1,0).
Each E either goes to F or returns through (j+1,j).
At α=y the sum decreases on the first row. E goes to
F. The F that does not loop goes through (i,i−1) and
(i−1,i−1) to (i−1,i−2), with the last transition
interpreted as the E₁ row at i=2. This decreases the
first index of the pair of consecutive indices, and
continuing reaches (1,0). For instance after (i−1,i−2)
the sum decreases until E₁. Thus the trajectory test
terminates on every pair.

For trajectories which never reach (1,0) use the
ordinary noncomb formulas of
[§2 of the one-position proof](2026-12-14-sole-uniform-one.md#2-v-is-not-a-right-comb).
Use just their i≥2 and E_j rules. That is, take
σ K(i,j) for i≥2 with opening H_{i−1}(A(n_{i−1},n_j)),
and σ² K(1,j) with opening H_j(V(n₀,n_j)) for j>0.
The V value is ordinary in every such calculation,
and the openings are J. Only the next K occurs.
There are no streams or L,B,E,G in these K rules.
Thus they give exactly the auxiliary K system of
§1, with finite closure on input roots. Their word
representatives and the checks modulo ≈ are independent
of any stream law, as required there.

For a trajectory ending at (1,0), use no new constants.
Compute back from ω₀, evaluating n_{i−1} · A(n_{i−1},n_j)
by the products already specified. Only the next stack
pair of the table is required. If it gives a stream,
that result is applied to w using §5. The core is then
rigid. If it gives an ordinary nonstack, the core is
ordinary too, and the remaining stack operators use
the ordinary mixed calculation. All resulting products
apart from (1,0) are ordinary. These equations again
hold on representatives.

The only special letter equation left to check is at
n₁ · n₀. In the body at two zero stacks the core is
n₁ · n₀ itself and all other operators add a prefix.
Their number is N, giving ω₀ as required. Thus (σa) · v
and a · A(a,v) agree modulo ≈ everywhere, including (1).
All products respect ≈ and realize application on words.
The auxiliary comparison of evaluated inputs is therefore
exact by §1. Every step above is uniform in the list
of leaves and the orientation. This closes the
periodic exception without addressing arbitrary bodies
in [Q005](../research/questions/Q005.md).
