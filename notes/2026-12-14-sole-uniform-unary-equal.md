# Recovering the comparison before a long unary substitution

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · ordinary argument, third part

Use the [definitions and estimates](2026-12-14-sole-uniform-unary-lift.md)
and [exclusions](2026-12-14-sole-uniform-unary-return.md).
We prove the following implication by induction
on the size of an actual common reduct.

    x,y ∈ D_B,    Φx ≈ Φy   ⇒   x,y have a symbolic common reduct.

All terms have the fixed stack, K and Q
bounds of part one. U,Z,S and ordinary
nonstack prefix counts are unbounded.
The threshold for N is as in part one.
Call a last predecessor on a left walk
**witnessed** if it is a C_m(r,v) or
S_m(r) with m−2>B. On comparing lengths
to r, a longer walk with witnessed last
predecessor is impossible.

## 1. Reduction to two raw terms

If both terms are pure copy the proof.
If only one is pure use part two §1.
The value h_c cannot match an ordinary
nonstack with nonpure stripped part
because stripping gives a return excluded
by part two §2. Two h terms must have
the same count and agree literally.
With ordinary positive prefixes strip,
use the smaller common reduct, and
restore the prefixes.

At a raw image only another raw image
is possible by part two §3. Otherwise
use the actual common reduct as follows.

* At a surviving ordinary unary name
  compare the parameters on a smaller
  common reduct. For W against an ordinary
  U a common surviving U would match the
  other parameter to r, impossible by
  part two §2. Two W terms with a common
  surviving U are identical.
* At a common J reduct, open first on
  either side as necessary. The symbolic
  exposures commute literally with Φ and
  their children are in D_B. Thus the two
  smaller child reducts give the result.
  This also works at W.

It remains to compare two raw images.
Write R_c(v) for either raw term, taking
one symbolic step and v=h_c in the T_c
case. The actual image before this step
can retain S only for T, and can retain
Z only for R_c(n₀). In either case a
common retained name forces identical
raw terms, since N+c determines c.
In the remaining cases there is a common
J reduct. Its right child supplies a
smaller common reduct for the two delays

    D(r,0,N,Φb),      b = I(0,c,v),

with the respective c and v. Indeed the
outer exposure has N+c layers, with its
innermost c layers absorbed in b.
The symbolic raw terms reduce to R₀(b).
The b belong to D_B.

## 2. The last layer of the delay

Let a=σ^{N−1}r. In the right delay the
first N−1 layers have rigid second input.
Each takes d left steps through literal
J nodes. Continue into the last layer
A*(a,Φb). At total left offset dN−1
from the right delay the results are as
follows. Here H_t(a) is the stripped value
of n_t · a as in [the product rules](2026-12-14-sole-uniform-both.md#1-a-name-for-a-product-that-may-request-itself).

| Φb | Result | Last predecessor if the walk has reached r |
|---|---|---|
| n₀ | r | C_N(r,V₂(a,n₀)) |
| n_t, t>0 | H_t(a) | |
| σ^p u with u rigid | J(u,D(u,0,p,a)) | |

For the first row the initial product of
the last layer is σ^N r. In the second
row it has one prefix on H_t(a). In
both rows the next product has the stated
stripped operator as exposed left child,
and all subsequent products attach by J.
In the third row the initial product itself
is the displayed J. Each step through that
layer to the indicated J is literal in
this row.

For t>0 another dt left choices from
H_t(a) reach r with last predecessor

    C_{N−1}(r,n_{t−1}).

Indeed, for t=1 the last product on this
walk is Z(N−1,r) in the U opening. For
t>1 follow the outer U and the layers
on rigid values down to the last layer,
whose first product is the indicated
one. Thus two stack rows compare only
at equal indices, by the witnessed last
predecessor. This gives identical b.

For two nonstack rows the literal descent
gives a proper common subreduct of their
u. The right children distinguish p=0
by the positive prefix of a. At p>0 the
right child reaches r after dp left
choices with last predecessor

    C_{N−1}(r,σ^{p−1}u).

This uses the same calculation, now with
a nonstack as the first input of each
layer. Equal delays therefore require
equal p. If one b is h_j then u=r and
p=N+j. This excludes ordinary nonpure
stripped arguments by part two §2, and
ordinary pure arguments by B<N. Thus
both are identical h_j. Otherwise the
stripped arguments are symbolic rigid
terms in D_B. Apply induction using the
proper subreduct and restore the p
prefixes by congruence. In all these
cases the two b have a symbolic common
reduct, as required.

## 3. A short right child

We record a local impossibility. Let
z=σ^p u be any ordinary nonstack. Then

    J(z · a,V₂(a,z)) ≉ C_m(r,v)     for m≥N−2

for arbitrary v, reading V₂ with the
designated square convention. The left
child comparison would give z · a ≈ r,
so u agrees with the left child of r.
To agree on the right V₂(a,z) must be
rigid. Its left walk reaches r or u
in at most h steps. Indeed with two
nonstacks each application goes left
to the stripped operator, including at
a designated square. But the opposing
right child has a right observation
σ^{N−4}r after d(N−3)−1 left steps.
Reaching r early is impossible by the
high return lemma. Reaching u early is
equally impossible since one left choice
from r gives its class.

This rules out the first row against
the third immediately, by comparing
the predecessors at dN−2.

## 4. Positive stack against nonstack

Suppose the last two rows compare. Then

    H_t(a) ≈ J(u,D(u,0,p,a)),    t>0.

Thus u reaches r in dt−1 left choices
with witnessed last predecessor. In
particular u cannot agree with r, ruling
out h_j. Therefore u is the image of a
symbolic rigid term in D_B. Take dt−2
left choices to the final predecessor,
which must agree with C_{N−1}(r,n_{t−1}).
Until reaching the predecessor itself
no raw image can occur. Its left child
would reach r too soon, against the
witnessed last predecessor. Thus all
prior projections commute with Φ and
stay in D_B, unless a pure term intervenes.
From a pure term of E_B the required
predecessor is impossible by the test
at k and the bound for paths with two
right choices. By part two §3 the
predecessor on the symbolic path must
itself be raw. Hence for some c≥0 and
ordinary z we would have

    C_{N−1}(r,n_{t−1}) ≈ C_{N+c}(r,z).

A T image here can equally be read as
its ordinary product. Compare the two
right delays.

* For t≥3, after d(N−1)−1 left choices
  the shorter gives H_{t−1}(σ^{N−2}r).
  Its U has index zero since t−1≥2.
  Thus its right child V_d on n₀ and a
  rigid value is a stack or has count
  at most h+2. On the longer side the
  right child here has count N−2, from
  the layer on a rigid value.
* For t=1 the shorter reaches r at that
  offset. The opposing right child would
  return to r with count N−2.
* For t=2, at that offset the shorter
  gives H₁(σ^{N−2}r). It reaches r at
  dN−1 with predecessor Z(N−2,r).
  If c≥1 the longer has a right child
  there with count N−1 on r, impossible
  again. Let c=0. A positive stack z
  reaches r strictly later with a
  witnessed predecessor. For z=n₀ the
  predecessor C_N(r,V₂(a,n₀)) would
  match Z(N−2,r). This is impossible
  since the latter's right child reaches
  r at d(N−2)−1 and the former's right
  child has the observation σ^{N−2}r
  later, at d(N−1)−1. Finally for z
  a nonstack the predecessor comparison
  is exactly the impossibility in §3
  with m=N−2.

This exhausts the comparisons. In
particular no bound on p relative to
N is used.

## 5. Conclusion

The induction proves symbolic joinability.
Decode it by Ψ in part one §2. Conversely
use the interpretation there into ordinary
terms with H replaced by σ^N r. For fixed
input words we have thus proved, under the
stated finite ground restriction,

    s[σ^N r/H] ≈ t[σ^N r/H]    iff    s[H] ≈ t[H]

uniformly for all N above the computed
threshold and all rigid r. The auxiliary
proof on D_B also applies to symbolic
expressions that did not come from words.

This is an ordinary proof. The two sides
still ask equality in a system with all
unary equations. The result does not
itself give a decision for either one.
Can the finite set of possible switches
between tied rules now be tested or
removed without knowing these equalities
in advance? The [general one-letter
question](../research/questions/Q005.md)
is open.
