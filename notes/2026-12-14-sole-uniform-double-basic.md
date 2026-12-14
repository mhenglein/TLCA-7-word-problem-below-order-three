# Two equal leaves in the periodic case

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-double-route.md) · ordinary proof, common definitions

Take

    P x y = x A,      A = y V,
    V = l₁ (… (l_m ((α α) w)) …),       m≥0,

with α,w,l_i each x or y. Call
(α α) w the core and the ordered
list of l_i the chain. Put N=m+2.
Take weak conversion ≡ on words,
which [C121](../research/claims/C121.md)
identifies with unrestricted βη
conversion on inputs. It permits
cancellation of a common P prefix
since P applied once cannot step
at that root.

## 1. Strategy

As in the [unlike case](2026-12-14-sole-uniform-periodic.md)
use three sorts of values with
specified word representatives.

* Stacks n_j represent P^j P, j≥0.
* Streams ω_i represent P^i T where
  T=(P P) P. Indices of streams
  are residues modulo N. Indeed
  T→P^N T in one step.
* Ordinary values are σ^p r where
  r is rigid, p≥0. The operation
  σ adds a P prefix. It increases
  a stack index or a phase by one
  in the other sorts.

A rigid term is a constant, a unary
name applied to another rigid term,
or J(r,v) with r rigid, v any value.
All are finite expressions. J represents
application. Some names have equations,
given as openings in this proof.
Free unary labels

    L_i(r),     B_{i,k}(r)   (k>0)

represent ω_i applied to r and to
σ^k r respectively. Use ≈ for the
congruence of the equations. Identical
labels on equivalent arguments give
equivalent values. There are no other
rules on the labels. When a recipe
uses a name it constructs the term,
without expanding its equation.

We will have a computable product
realizing word application up to ≡,
respecting ≈, with every equation
true on representatives. It will have

    n₀ · v = σv,
    (σa) · v ≈ a · A(a,v)                               (1)

for all values, where evaluation
of A uses this product. In particular

    ω_{i+1} · v ≈ ω_i · A(ω_i,v).                       (2)

The corresponding word identity
already holds by one contraction
and periodicity. On interpreting P
by n₀, (1) gives invariance under
weak reduction modulo ≈. Thus C121
and realization give equivalence of
the two input words exactly when
their values agree modulo ≈.

## 2. Ordinary products

Use the following notation on words
or in any calculation where the
required layers are available.

* T^r_{a,b}(v) for 0≤a≤b applies the
  layers A(σ^j r,−) at j=b−1 down to a.
  In particular T^r_{a,a}(v)=v.
* I_j(v) applies A(n_t,−) for t=j−1
  down to 0.

On words, removing the indicated
prefixes by successive contractions
gives

    (P^p r) v ≡ r T^r_{0,p}(v),     n_j v ≡ P I_j(v).   (3)

Use

    Y_p^r(v) = J(r,T^r_{0,p}(v))

for an ordinary operator σ^p r. At
p=0 this works immediately on **any**
input. First use Y for ordinary v.
In every layer on two ordinary inputs
evaluate the indicated square of
σ^k u by the name S_k(u) with
representative (P^k u)(P^k u),
using J(u,u) directly at zero.
The core is J of this rigid square
and the value of w. Hence the chain
and the final y use only ordinary
operators on rigid arguments.

For Y_p on rigid arguments define
these products by induction on p.
The layer operators have counts
at most p−1 and the current second
argument is rigid. Every layer
returns a J. Now arbitrary ordinary
inputs work too. Even the first
layer needs only the square name
and the already available products
on rigid arguments. Thus Y realizes
application by (3), by the same
induction with actual squares on
representatives. Use

    S_p(r) → Y_p^r(σ^p r)           p>0.

The only new square indices here
are at most p. The root is J with
left child r. This equation justifies
all designated squares and therefore
(1) on ordinary inputs. On rigid
v, T^r_{a,b}(v) gives b−a successive
left J steps to v, each with rigid
right child. The operations are
contexts on the rigid arguments
at fixed prefix counts.

## 3. Stream pairs

Use E_{i,h} for ω_i · ω_h with the
corresponding representative. Open

    E_{i+1,h} → L_i(L_h(C)),

where C starts at J(E_{b,b},ω_z).
Here b is i for α=x and h for α=y,
and z is chosen from i,h by w.
Apply the chain to this core from
inside out using L_i for x and L_h
for y. This is (2) on representatives
by the assigned meanings of the free
labels, independently of any subsequent
test for using a label. We will check
(2) for actual products as well.

## 4. Effective comparison and marking

The [α=y](2026-12-14-sole-uniform-double-y.md)
and [α=x](2026-12-14-sole-uniform-double-x.md)
constructions below finish the
auxiliary equations **before** any
test on classes. Each supplies
finite effective closure on the
names in a given comparison. Each
active unary opens to J with left
child its rigid parameter. Ground
rules expose J or a free label.

By parallel opening, ≈ is equivalent
to having a finite common reduct.
Indeed reductions inside a parameter
can be repeated in every copy after
opening the root, and there are no
other different overlaps. Thus a
closed finite selection suffices
for the two given values. Applying
the [finite comparison theorem](2026-12-14-sole-uniform-projection.md)
is legitimate. Treat stream literals
as extra stack symbols, and each free
label F(r) as J(r,ρ_F) with a fresh
literal ρ_F reserved for that label.
These tags can occur only as right
children in their designated position.
Forward reducts decode back to the
original syntax. Unbounded labels
cause no difficulty since only the
chosen finite rules and the inputs
are used. This also proves that
exposing at the root preserves the
corresponding children up to ≈,
with all free labels, counts and
sorts distinguished. In particular
a common reduct retaining a name can
itself be opened there.

Mark an expression if it contains
a stream, a free L or B, E, or a
further marked ground name specified
in the x case. Marking is invariant.
Ordinary active unary templates
preserve their parameter and have
no marks elsewhere. Each ground rule
preserves the presence or absence
of marks.

Use the **left child** at an exposed
J and the **parameter** at an exposed
L or B for the principal projection,
recording J or the label encountered.
It is defined on classes. From an
unmarked term it remains unmarked.
Each step at a free symbol, J or an
active unary goes to an immediate
subterm. Thus an infinite path
remaining marked must reach one of
the marked ground rules.

* From E_{i+1,h} one reaches E_{b,b}
  through L labels and a J. For α=x
  the eventual diagonal index decreases
  by one each time. For α=y the
  diagonal index h stays fixed, but
  L_{h−1} and L_h both occur at each
  such transition.
* The only other possibility is the
  G cycle in the x case. It has no J.

A nonempty return to a marked class
would repeat its sequence of labels
indefinitely. In particular **no
marked return containing a J uses
at most one phase**. Let λ(r) count
initial J steps taken while marked,
stopping on an unmarked term or
an L or B. This is finite, computable
and invariant under ≈. For marked
J(r,v) it is 1+λ(r), including
when r is unmarked.

## 5. How to apply a stream

We describe the common procedure
when **x occurs in V**. There is a
[separate argument](2026-12-14-sole-uniform-double-pure.md)
when it does not.

For each phase i and ordinary
σ^k r, construct C_{i,k}(r)
representing V(ω_i,σ^k r). Put

    U_{i,k}(r) = T^r_{0,k}(C_{i,k}(r)).

The case proofs give an explicit
calculation on classes before
defining stream application. C is
rigid and marked and λ(C)=c(r)
is known independently of k at
fixed i. Every surrounding T layer
retains the marked rigid input as
its left child. Thus λ(U)=k+c(r).

Use H_{i,k}(r)=B_{i,k}(r) for k>0,
H_{i,0}(r)=W_i(r). Define W_i(s)
on a rigid s by the following test.

1. Expose s. Require a J(r,u) with
   marked rigid right child u.
2. Take k=λ(u)−c(r), requiring k≥0,
   and test u≈U_{i,k}(r).
3. On success return H_{i+1,k}(r).
   On any failure return L_i(s).

This test for deleting a layer
will be called a trim. Only k=0
recurs and λ(r)<λ(s) on success.
Every branch respects ≈ by the
exposure properties. It realizes
application of ω_i to s on words
by induction, since J(r,U_{i,k}(r))
represents A(ω_i,σ^k r), and (2)
already holds on words. Define

    ω_i · σ^k r = H_{i,k}(r).

As soon as C agrees with **actual**
products in V modulo ≈, the resulting
A is J(r,U_{i,k}(r)). The test then
gives (2) at every ordinary operand.
At two streams the rule in §3 always
works, because the core has a stream
right child and the remaining L
arguments after it have free roots.
None can trim.
