# A single slot with simultaneous unbounded jumps

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-jumps-route.md) · ordinary proof, part 1

Use P x y=x A with A=y V, V from

    E_s = (x x) (x^s y)           s≥1
    F   = E_s | x F | y F | F F.

Here x^s y has s applications by
x from the left, nested to the right.
Each occurrence can have its own s.
The grammar specifies an ordinary
syntax tree. It can also be recognized
by finite parsing. Its distinction
between a binary step F F and a
unary x F or y F is syntactic.

Read a path in A. At x F or y F
take F, at F F take the first F.
Stop at E_t. Count on this path

* g occurrences of y F including
  the initial y V,
* a occurrences of x F **plus one**
  for the initial x outside A,
* b binary F F steps.

For the g successive y operators,
let b₀,…,b_{g−1} count the binary
steps after that operator up to the
next y or the terminal E_t. Thus
their sum is b. Let T be the largest
s anywhere. Write h for the height
of A with leaves at zero and use
L≥2h+10 below.

## 1. Use of the short table

Every F is a noncomb. Removing
initial leaf operators of V leaves
either F F or E_s. In the latter
case x^s y is a nonleaf. Thus case
One of [the counts](2026-12-14-sole-uniform-brief-counts.md)
and [the products](2026-12-14-sole-uniform-brief-products.md)
applies. Use §§1–2 of the product
proof **without** its numerical test.
In particular K(i,j) represents
the rigid part of n_i · n_j at i>0.
The count is 1 at i>1 and 2 at
i=1,j>0. At (1,0) it is the number
of removed initial operators plus
2 for F F or plus 4 for E_s.

Abbreviate

    M_j = K(1,j)       j>0,       R_p(u) = U_{0,p}(u).

Write σ^q u for a nonstack with
rigid u. Its stripped term is u.
Recall n₀ adds a prefix, and on
nonstacks

    n_{i+1} · σ^q u = σ U_{i,q}(u).

On two nonstacks the product with
operator σ^p u is J(u,D_p(u,v))
where D takes A layers with first
inputs σ^{p−1}u down to u, starting
with v. On right stack n_j at p>0
use C_{p,j}(u), opening to that J
formula. The designated square of
σ^p u is S_p(u), with the direct J
at p=0 as in part 2 of the short
calculation. The only new names in
a product of two nonstacks are S
with indices bounded by the maximum
of their two counts.

On a nonstack second input every
A layer gives a literal J with
left child the stripped input, by
the final y. Thus on a nonstack v
the left path in D_p(u,v) for p>0
takes p steps to stripped v. In
particular U_{i,q} opens with i+1
literal left steps to its parameter,
by the layers with n_i down to n₀.
S and C need just one step. Every
F has a nonstack result on all
assignments. This holds at E_s
since a product never gives n₀.
It is preserved by both unary steps
and a binary step.

## 2. Names in the openings

Take L also at least all indices
in the two evaluated inputs, with
an index here meaning any numerical
subscript of a name. Use the following
set of names.

* K through L in both coordinates,
  including M through L.
* U through L in both coordinates,
  and C through L in both coordinates.
* All S and all R.

Here is the full list of possible
escapes, including ones within these
last two infinite families.

**M_j.** At n₀,n_j with j>0 the
core E_s gives exactly

    n₁ · n_{j+s} = σ² M_{j+s}.

Above it x adds one prefix and y
gives one prefix on U_{j−1,q} where
q is the current prefix count.
A binary step acts on two nonstacks.
All counts on F are bounded by h+2,
by induction from two prefixes at
the core. The actual M_j opening
is the stripped result of n_j on V.
Thus the only escape past L is
M_{j+s}. At K(1,0) replace j by
zero in the core formula. Both
unary steps now just add a prefix
and every name is within the bounds.

**K(i,j) for i≥2.** Put l=i−1.
At n_l,n_j the square is an ordinary
nonstack with base K(l,l) and count
one or two. The first x on n_j in
x^s y gives a nonstack with count
at most h+4, allowing K(1,0).
Subsequent x applications give
one prefix on U. Thus E_s is rigid.
Every unary step on F with a positive
stack gives one prefix on U with
first index at most L−1. Zero
adds one prefix. All counts above
the core are at most h+1 and a
binary step is rigid. The two stacks
in n_l · A(n_l,n_j) have the same
bounds for their actions, so all
names fit.

**U_{i,q}, i>0.** With positive
first stack n_l and a nonstack
second value, the first x in x^s y
gives one prefix on U_{l−1,q′}
where q′ is the second count.
The later calls use count one.
E_s again gives a rigid result.
Further x steps give one prefix,
y and binary steps give rigid
results. Across the layers q′
is q or zero. The final layer at
n₀ has a rigid second operand
since i>0. It uses the next
calculation at count zero.

**R_p.** At n₀,σ^p u, E_s gives

    n₁ · σ^{p+s} u = σ R_{p+s}(u).

Every x adds one prefix, every
y or binary step gives a rigid
result with only S calls added.
The counts on F are at most h+1.
Thus apart from R_{p+s} only S
is needed, with indices at most
max(p,h+2). A rule for S_k uses
only S through k by the two
nonstack calculation.

**C_{p,j}.** In the first layer
the inputs are σ^{p−1}u,n_j.
The first x on n_j in x^s y gives
C_{p−1,j}(u) at p>1 and J at
p=1. The other x operations in
the core act on nonstacks. The
operator square is S or J. E_s
is rigid, further x and binary
steps are rigid and y either adds
one prefix or returns one on U
with first index j−1. The remaining
layers are on nonstacks. This gives
only the stated U,C and S through L.

Hence the only ground jumps beyond
L are in M rules, and the only
unary jumps needing an unbounded
chain outside these finite ranges
come from R. In particular both
jump maxima are exactly T on the
respective large inputs. The jump
can be arbitrarily large even on
the single core E_T. Both are
genuine occurrences since ordinary
products preserve their rigid
arguments as subterms. For this
last assertion use the left child
for the operator and the left
path through D, or D₀ itself,
for the operand. The U symbols
keep their parameter as well.
