# One prescribed argument suffices

14 December 2026 · [issue 432](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/432) · ordinary proof for review

Take

    P x y = x (y x V₂ … V_d),    d≥3,

with every V an application tree over x,y containing neither x x
nor y y as a subtree. **Full βη conversion of any two closed P-trees
is uniformly decidable in this list.** This includes
[the two copies](2026-12-14-sole-uniform.md) and
[the second y](2026-12-14-sole-uniform-second.md).
For the non-growing case use the
[finite automaton construction](2026-12-14-sole-uniform-finite.md).
The main difference is that an F rule can now lead left to a
larger F. We use only a bounded initial part of a positive
sequence for alignment.

## 1. Values and changes to the groups

Use the product, names, projection and deletion principle of
§1 of the two-copy proof, with A(x,y)=y x V₂ … V_d.
Let h be the maximum tail height, including V₂. Put R equal
to the maximum of zero and u−1 for occurrences (y^u x) y
in any tail, again including V₂. The transfer is still
[C121](../research/claims/C121.md).

The two-nonstack induction is unchanged because every bottom
pair is mixed. In the left-stack induction at n_j with j>0
the spine in A(n_{j−1},b) starts at b · n_{j−1}, rigid by
the preceding stage. Every nonleaf in a tail contains b.
In the right-stack induction at positive j, A(a,n_j) on
a nonstack a starts at σw with w rigid. The second argument
is either n_j or a nonstack, giving Q_j(w) or a rigid product
on two nonstacks. Tail computations still have at most one
prefix on nonleaf nonstacks, since the only available stack
is n_j. Calls on a with this stack have lower prefix count
than the original call on σa. Thus mixed products retain
support with the same b bound as before.

Read a left observation at each exposed J and count offsets
from zero. For a rigid input the complete block from A(n_t,−)
is now

    W_t = c_d … c₂ t,      c_j = t if V_j=x, and * otherwise.

A nonleaf is a nonstack in this evaluation. A run of index i
is W₀ … W_{i−2}. At positive K(i,j) the first product is
σ K(j,i−1). The second gives either a unary name or a J,
each with left child K(j,i−1) and nonstack right child
after exposure. The run of index i at the start of K(i,j)
is followed by d−2 entries for V_d through V₃ and a final
star, d−1 entries in total. We reach K(j,i−1) at di−1 as before.

At F_i the first product is n_i. Let v be V₂ evaluated at
(n_{i−1},n₀). The second product is σw where

* w=K(i,t) if v=n_t,
* w=H_{i−1}(A(n_{i−1},v)) otherwise.

The third product is rigid. If the whole rule for F₁ at d=3
has root Q_t(w), replace it once by J(w,A(w,n_t)) using
the unchanged unary equation. This preserves congruence,
support and the last-opening bound. Every K rule now opens
to J. For i>1 the F_i sequence begins with a run of index i
and has **another** such run at di−2, on arrival at w.
The latter need not be the beginning of a literal constant.
For example V₂=(y (y x)) y gives v=σ F_{i+1}, and the
left path through w reaches F_{i+1}.

At a positive pair with i>1 the literal alternatives are
still K(j,i−1) and K(i−1,j), the latter present if x y
occurs. At F_i any extra spine literal K(i,t) above is
either F_i or has coordinates differing by at most h+1.
Indeed a positive numerical t at i>1 comes from y^u x,
giving t=i−1+u. At i=1 use the height bound. The argument
for E_j is unchanged. This proves the support statements
of §2 of the two-copy proof. The upper bound on b of a K
opening remains max(i−1,j)+h+1.

## 2. How many decreases can precede the first literal?

Consider contexts on rigid holes without K. Take the left
observations through their syntax until first reaching a hole.
Ignore initial prefixes. At J with a stack on the right record
its index, at every other J or unary name record *, and enter
the operator or parameter. This finite word is denoted τ.

Let B_m consist of arbitrary finite concatenations of

* a star or a single numeral ≥m,
* W₀ … W_{t−1} for t≥m, with the very last entry optionally
  replaced by a star when t>0.

If m≥l then B_m⊆B_l. Call a context safe when at **each**
subterm J(r,n_j) or Q_j(r) we have τ(r) in B_j. In particular
after a numeral j in a safe left trace, the rest of the trace
to the hole belongs to B_j. Write R_m for safe nonstack
contexts with τ in B_m. A single hole belongs to every R_m.

**Closure.** A product of two R_m contexts stays in R_m.
It only introduces J's with nonstack arguments. The new trace
prepends one star to the stripped operator trace. Both assertions
follow in the two-nonstack induction, since prefix stripping
preserves the conditions and no new stack or unary name occurs.

Both products between n_j and an R_j context stay in R_j.
Prove the left-stack assertion first at each j. At zero it
only adds a prefix. At j>0 evaluate the successive layers
A(n_t,−) for t=j−1,…,0. At layer t the operand belongs to
R_t. All nonleaves use that operand, so the already proved
mixed cases at t and the two-nonstack result give R_t for
the computed nonstacks. The layer prepends W_t, with the
last entry replaced by * for a prefixed operand. Indeed
a prefixed operand applied to n_t has its stripped operator
on the left and a nonstack right child. Only the innermost
layer can have a prefixed operand. Thus the final trace
prepends one allowed word for B_j. The final prefix does
not affect it.

For the other order a rigid operator gives J with the required
B_j suffix. A one-prefix operator gives Q_j with that suffix,
and at j=0 further prefixes give Z. The remaining case computes
A(a,n_j) as in §1. All nonleaves lie in R_j by the preceding
left-stack result, two-nonstack closure, direct cases and the
induction on the smaller prefix count. The final product uses
two R_j inputs. This proves both assertions for every j.

Consequently projecting inside a safe context preserves safety
up to entry into a hole. In particular Q_j(r) has r in R_j,
so A(r,n_j) is safe. For Z use m=0. Both openings expose the
parameter on the left. The property is hereditary on taking
subcontexts.

**Counting pieces.** Put M=2+max(d+h, heights of the two input
application trees), with height zero at a leaf. The left trace
of any projected rigid term before reaching its first literal
K is a concatenation of at most M safe traces. Here projections
may continue in the full system past any proposed stops.

To verify the bound, evaluate a tree of stacks. At one product
of two stacks a nonstack result is σK. At any other product
replace each stripped nonstack input by its own opaque hole,
keeping its prefix count. By closure the result is a safe
context, commuting with substitution. A subterm either lies in
a substituted input or comes from a subcontext which leads
left through one safe trace to a substituted input. Induction
on tree height gives at most that height many traces, including
for subterms. This covers initial values and the inner A of
a K definition, of height at most d+h. The outer H_{i−1}
adds at most one trace by the left-stack result on a rigid
hole. The exceptional F₁ replacement above adds at most one
instead of that outer H.

After the input or the most recent K opening the current term
is a subterm of that base expression or a safe context on a
rigid subterm of it. For a unary opening directly in the base,
take its parameter as the opaque hole. For subsequent projections
use preservation of safety until entering the hole. Thus at
most one further trace is needed. This bound does not count
the number of unary openings.

## 3. Local extraction

Set

    T=h+10,   c=2M+8,   L=c+2,
    m = maximum b on the inputs,
    a=4(m+h+L+T+10),   s=4a.

Consider an initial positive pair K(p,q) whose smaller
coordinate is ≥a−L−c−1 and whose difference in absolute
value is ≥h+10. Call its larger coordinate H. Through the
first c+5 groups both coordinates exceed T+h+3. They alternate
large and smaller first indices by (i,j) ↦ (j,i−1), dropping
both coordinates by one every two steps. Within any three
groups beginning with a large index the smaller middle index
l differs from the preceding index by at least h+9.

**Claim.** A projected rigid t matching K(p,q) in left
observations has its first literal at the start of one of
the first c groups, exactly the pair at that start.

First force an early literal. For each of the first M triples
of consecutive groups large, smaller, large (allow the last
group of one triple as the first of the next), take the
interval from the last numeral j of the first run to the
first zero of the third run. These intervals are disjoint.
We have j≥l+3. The interval contains l−2 at the end of
the smaller run, followed by a zero without an l in between.
Indeed the smaller group's short part can give only l−1,
its large second index, or a star. In B_j the symbol l−2
has to be inside a full group W₀ … W_{t−1} with t≥j.
Before a subsequent zero it must pass through W_l, which
still displays l even with the optional last change. Therefore
no interval can fit in one safe trace. If no literal had
been met by the end of these intervals, M disjoint intervals
would need M distinct boundaries between at most M pieces.
The first literal is thus encountered by group 2M+1, numbering
from zero.

We give the local parsing details. A run of index v≥T−1
starting in this initial region starts at a group boundary.
Its d-th entry is zero followed by more than d zero-free
entries. All zeroes here are in W₀, whose last entry is zero.
This forces the beginning of W₀. At a genuine group of
index i<v the one-based entry di would have to be i−1, but
instead it begins the next W₀ with zero or star. Thus i≥v.
Only the first two blocks and, if needed, the entry just
after the current group are used in these tests.

Suppose a literal K(e,f) occurs here with e≥T. Its run
aligns to some actual K(i,j) with i≥e. If f=0 the second
e run at de−2 is strictly inside this positive group. If
f=1 the next constant is E_{e−1} and then F_{e−1}, giving
an e−1 run at de+d−2. This is strictly inside the current
group if e<i, and d−1 places into the next if e=i. Neither
is possible. If f>1 and i>e, the one-based entry de of
the literal sequence begins the next W₀, contrary to e−1
in the actual run. Thus e=i. Comparing K(f,e−1) and
K(j,i−1) at the following start forces f=j by the same
entry test for the shorter of f and j. If e<T≤f, advance
de−1 to K(f,e−1). The previous reasoning would force its
small second index to equal a large one, impossible.

Finally, a first literal with both coordinates below T cannot
delay the test. By the next full group an observed numeral
exceeds T+h+1. Until reaching a literal of size at least T,
left observations after a small literal are at most T+h+1
by the bounds on its opening. Hence there would be a first
large literal by group 2M+2. The parsing just proved forces
both its coordinates above T+h+2, whereas it was supplied
by a small literal. This is impossible. All local tests fit
inside the stated initial region, including the extra group
when shifting a small first coordinate. This proves the claim.

## 4. Using both directions of extraction

Use the same positive restriction as [before](2026-12-14-sole-uniform.md#4-stop-before-reaching-large-e),
with these larger a,s. Stop at K(a,H), H≥s. Closure and the
absolute difference argument without x y still apply by §1.

Suppose such a stop equals a different reached t. By §3 its
first literal is a genuine later pair among the first c groups.
K(H,a−1) is forbidden. Thus its maximum is strictly below H,
its minimum at least a−c−1, and the difference exceeds h+1.
The input bound excludes input-only provenance, since the
maximum is at least H−c>m. As in the two-copy proof the
entire support is contained in this pair and its swap.

In the full system follow L occurrences of x y from K(a,H)
to K(a−L,H). Every rigid term on the route has first literal
of maximum H by the two positive successors. If the opposing
side first needs to open a K, it is still one of the two
swaps. Both have difference at least H−a−1≥h+10. Now apply
§3 **with this opposing literal as the initial pair** and
the rigid term on the route as the projected term. The latter
was reached from the input by continuing in the full system.
Its first literal would be among pairs of maximum strictly
below H. This is impossible. At the endpoint, applying §3 in
the original direction forces a minimum at most a−L, again
impossible. This use of local extraction in reverse avoids
any bound on the eventual left trajectory of a small F.

Delete the rules at the stops by the common-reduct proof.
The F bounds and cuts now apply as in the two-copy proof.
For i>1 the added possible spine F has index i. At these F_i a zero-column
tail record still comes only from (y^u x) y. The selected
subtree at a positive rise R contributes F_{i+R} at every
F_i, even in V₂. All active F openings inside the cut have
positive sizes bounded by k+R+h+2. In the R=0 case use
[the finite comparison](2026-12-14-sole-uniform-finite.md)
after the bounds below. In the R>0 case a nonstack reaches a
stop or **some** F_i by the sum drop at positive transitions.
Follow the chosen jumps directly from i, without needing
a left path to F₁.

## 5. Unary openings when V₂ is large

Use §§5–7 and Appendices B–C of [the length paper](../paper/length.tex)
as in the [two-copy decision](2026-12-14-sole-uniform.md#5-the-other-two-finite-bounds).
Distance to an inert K for R>0 only uses the accessibility just
proved and the unchanged unary left child. The unary upper
bounds still apply. At A(n_t,b) with b a nonstack the operator after the first
product is rigid. At A(z,n_j), j>0, the first product is
σH_j(z). The second product either calls Q_j or uses a
nonstack operand. At j=0 the corresponding stack case gives
Q₀. All other arguments are covered by the same tail induction
including V₂. No higher Q can be introduced.

For Z_k with a=σᵏz, write v=V₂(a,n₀). In c_k=A(a,n₀)
the second product is (σa) · v. If v is a stack then V₂=y
and this is Z_k(z). Otherwise it is a J with left child z.
The second product has left length one in both cases.
New positive indices from tails are bounded by max(h,k+R)
by the same prefix count as in Lemma 7. Thus the R=0 finite
ranges are closed. Each later argument adds one to left
length. Each preceding layer c_i=A(σⁱz,c_{i+1}) adds d.
The right length is d(k+1)−1 as required. In the preceding
layers every argument after the first has stripped length at
most ℓ(c_{i+1})+h, including V₂, and the first has length
zero. This gives the same short-gap test.

For R>0 suppose the selected occurrence is in V₂. The route
from Z_k(z) to the second product is right, then dk+d−2 left
choices. Earlier positions in c_k are covered by the height
bound as in Appendix B. Here v is a nonstack with at most h
prefixes, since it contains the selected application and
cannot itself be y^u x. The second product has left child z,
so any match with Z_k is a permitted return. In detail put

    v_{k+1}=v,        v_i=A(σⁱz,v_{i+1})    (i=k,…,0).

The product is J(z,v₀). One right and d(k+1) left choices
reach stripped v. In each layer the left length after the
first product is at least the stripped length of v_{i+1}.
Subsequent right lengths are at most that stripped length
plus h by the two-nonstack calculation. The first product
has right length zero unless the operand is prefixed. Then
the operand is v and the bound is dh. As in Appendix B,
the differences are too small for a marked match. Inside
stripped v follow the selected copy as there. If the selected
tail is later than V₂, turn before the second product. In the
two-nonstack layers used within a tail, V₂ obeys the same
height estimate as every argument after the first. This
verifies the path and return hypotheses with R as actual
rise. Projection from the finite ceiling and the final
two-list comparison need no further change.

This ordinary proof prescribes **one** x after the head y.
The case of an arbitrary first argument, equal bottom pairs
in the tails and the general [one-letter question](../research/questions/Q005.md)
remain outside the conclusion.
