# A decision for each letter with first slot x and at least three slots

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-pump-route.md) · ordinary proof

**Claim.** Fix an arbitrary letter

    P x y = x (y x V₂ … V_d),      d≥3.

There is an algorithm deciding βη equality
of the translations of two finite P-trees,
with no promise of normalization. This
includes every positive tie in the
[two-square table](2026-12-14-sole-uniform-both.md).
The assertion is for **each fixed letter**.
The proof uses three integers depending
on P. We do not know how to compute them
uniformly. The additional integer for
the unary restriction has a computable
upper bound.

Use [C121](../research/claims/C121.md)
and §1 of the two-square proof for the
exact value comparison. Use the
[fixed-letter ground reduction](2026-12-14-sole-uniform-retain.md)
with its two integers. In particular
for any given two input values we have
a finite restriction to K rules with
both coordinates through c₀. We may
**increase** c₀ arbitrarily since any
retained equality proving a positive
answer persists and every retained
proof is sound for full equality.

## 1. A single count over all ground restrictions

Take any c≥1. Keep just K equations
through c in both coordinates and all
unary equations. Choose b≥2h+2 large
enough for these K and the stack,
K and Q indices in all their openings.
Use h≥1 bounding all slot heights.
Enlarging b to include inputs is allowed.
The syntax with these three bounds is
closed under forward reductions. Inert
K within these bounds are permitted.

Use T_i from [recognition](2026-12-14-sole-uniform-recognize.md),
with the [width and effective lower
bound](2026-12-14-sole-uniform-prune.md)
on i for c,b. In particular

    w = 8(h+d+3),    i−w < j ≤ i

gives 2w boundary symbols U_j,Z(j,−).
The allowed triples c,b,i can be made
arbitrarily large in each coordinate.
For each symbol α ask whether in this
system **on a fresh rigid variable z**
there exists a literal J in T_i equal
to α(z). The J may use z. All answers
of yes are uniformly enumerable together
with their witnesses. Count each symbol
once. Identify the questions at different
i by type and offset i−j.

### Persistence

Increasing c,b preserves any proof,
provided the new bounds are valid. An
inert K newly given a rule does not
invalidate an old proof. We also need
persistence from i to i+1, at the same
offset. Use the interpretation sending

    z ↦ σz.

Here σ adds one prefix. The interpretation
of [part one §2](2026-12-14-sole-uniform-unary-lift.md#2-interpreting-the-variable)
works for one prefix. To check this
directly send J to ordinary product,
map other ordinary constructors literally,
and at unary names on z add one to the
U,S or shifted Z index, sending Q_t(z)
to (σ²z) · n_t. An inert z is equal only
to itself. The nonstack identity

    (σv) · a ≈ v · A*(v,a)

uses just the unary equations. It gives
the Q and Z openings, and the checks
of the designated square, U and ordinary
products are the same. No ground equation
beyond those already active is required.

The image of a term in T_i belongs to
T_{i+1}. All rigid terms except bare z
remain rigid. Thus a J introduces a
nontrivial product only at left child
z. On a stack operand this gives Q,
and on a nonstack it inserts a layer
on two nonstacks with no new labels.
At Q_t(z) use the mixed bound or Z(2,z)
at zero. The only large indices that
increase are on z, by one. The b
bounds are unchanged.

Finally the explicit J witnessing a
yes still gives an explicit J. At U_j(z)
the exposed left child has a J exposure
itself and cannot agree with z. At
Z(j,z) the exposed right child is rigid,
hence its image is at least a nonstack.
These observations follow by projecting
the original equality. In neither case
can a J with left z and right stack
intervene at the root. This proves
persistence. Equivalently one can pass
straight to a larger i by iterating
the map. The arithmetic lower bound
on i is needed for using the recognition
proof, not for interpreting equalities.

### Choosing the instance

Take the largest number n of yes answers
**ever attained** on an allowed triple.
It exists and 0≤n≤2w. By persistence any
lower bounds on c,b,i can be imposed and
the maximum is still attained. Indeed
take a maximizing triple, enlarge c,b
as required, and then increase i also
to satisfy the new effective lower bound.
This is one integer for P, independent
of the instance or the ground restriction.

Dovetail the searches for all triples
with c≥c₀ and T_i containing both inputs.
Take any one triple at which n distinct
successes have been witnessed. At n=0
take the first allowed triple immediately.
All positive answers at that triple now
have finite proofs in hand. This is the
only additional nonuniform information
used after the ground reduction.

## 2. Retention with two unary symbols per index

For this triple write ≈ for equality with
all unary equations and ≡ after keeping
U and shifted Z equations through a
finite cutoff m≥i. Take m large enough
for the finitely many saved proofs,
including their use of K definitions
and the labels in the selected witnesses.
Keep all Q and S equations. All comparisons
here have the same c and b. Write small
for membership in T_i and say a term has
a small representative when it is **≡**
to a small term.

A boundary instance on a small argument
that is ≈ to any small explicit J has
a small explicit J representative under
≡. Indeed [change of argument](2026-12-14-sole-uniform-prune.md)
gives a yes to the corresponding question
on z. Use the saved proof on the present
argument by rigid substitution. In
particular the saved proof need not be
the original proof and the new J can
differ from the original J.

The issue with simply using [ground
retention](2026-12-14-sole-uniform-retain.md#2-retaining-the-comparison)
is that two instances of the same symbol
may agree in ≈ on parameters not yet
known equal in ≡. We include the pairs
of intermediate terms along their
parameter paths.

**Representatives for a pair.** Call a pair
admissible if either of the following
conditions holds.

1. Both terms have small representatives.
2. For the **same** boundary U_j and
   1≤q≤d−1 they have respective ≡
   representatives L^q U_j(r), L^q U_j(s)
   for some small rigid r,s.

Here L is exposed left choice without
any use of a right sibling. All steps
through this spine are available in ≡
since U_j and Z(j,−) are both active.
The second case need not give two small
representatives. Its last position consists
of the Z instances themselves. It is also
convenient to speak of the paired spine
at q=0, covered by the first case.

**One step.** Let an admissible pair be
≈ equal, rigid and not already ≡ equal.
Then both expose J in ≡, and their left
children are an admissible pair. Moreover
one of the following rules suffices to
restore ≡ equality of the pair.

* Restore from ≡ equality of both pairs
  of children, which are both admissible.
* Restore just from ≡ equality of the
  left children.

In condition 2 the latter rule applies.
Equality of the left children gives
equality of r,s by following the remaining
left steps. The original representatives
are equal by congruence. The new left
pair belongs to the next position, or
has small representatives r,s at the end.

For condition 1 use the two small
representatives. If both have boundary
root then [recognition §3](2026-12-14-sole-uniform-recognize.md#3-two-short-tests)
forces the same symbol at the same index.
Use just the left children as above for
U and directly for Z. Otherwise a
nonboundary representative exposes a J
with small children, unless inert. An
inert K or extra inert constant can
only match itself under ≈ too, contrary
to the assumption. If the other
representative has boundary root, use
the saved presentation just proved.
Thus both have ≡ presentations by J
with small children. This gives the
first rule by projection. In all cases
having a J exposure passes from any
≡ representative to the actual term,
as do the child classes. In particular
a label above m, now free, cannot be
the actual root here.

**Induction.** For an admissible pair
with a common reduct under ≈, prove
≡ equality by induction on the size of
that reduct. A stack or surviving constant
requires identical literals. Matching
prefixes give the smaller comparison by
stripping on representatives too. We
may dispose of ≡ equality at any point.

At a common J reduct use the one-step
fact. Each actual child pair reduces to
the corresponding proper subreduct,
since one can open first and then
reduce parameter copies. Induction on
the required children proves the result
by the indicated restoration rule.

At a surviving unary name both actual
terms have that name. Their parameters
have a smaller common reduct. The name
is active in ≡ by the one-step fact
unless we are already done. To reach
both parameters take one left step, or
d left steps for U using the actual
spines. Apply the one-step fact successively
along those choices. Equality in ≈
continues by projection. If ≡ equality
is reached before the end, project it
to the parameters too. Otherwise the
two parameters are admissible and the
induction applies to their actual smaller
common reduct. In either case congruence
for the surviving name finishes the
argument. We have not used induction
on the size after expanding that name.

Thus every comparison of small terms
is retained. The converse follows by
inclusion of the rules.

## 3. Finite decision and qualifications

The argument starts with input terms
in the permitted syntax. Restricting
K and Q indices and stacks by b loses
no comparison by the forward bounds
and common reducts. In the retained
system bound S by the maximum in the
inputs and all retained K,Q,U,Z
definitions, including zero. An opening
of S uses two nonstacks and cannot add
a larger S. Bound inactive U,Z literals
also by the finite support of the inputs
and retained definitions. Only finitely
many names are needed since forward
uses remain in these bounds. No bound
on lengths of composed contexts is
required.

The [finite comparison](2026-12-14-sole-uniform-spines.md)
applies exactly as in [the two-square
decision](2026-12-14-sole-uniform-both.md#6-the-decision-and-the-missing-case).
At U a final Q or Z on the parameter
is active since m bounds both labels
with the shifted convention. The other
unary openings have the parameter as
their exposed left child. Inactive names
are free. This finishes the fixed-letter
decision, including two divergent inputs.

This result is an ordinary argument.
It extends the per-letter subfamily
in [issue 439](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/439)
to the stated arbitrary lists. It needs
neither a syntactic exclusion at a
positive tie nor an assumption that
finite observations determine a common
reduct. It makes no claim about d=2,
other first slots or more general bodies.

**Uniformity remains open.** The
ground reduction uses an eventual upper
bound on its count together with an
onset for that bound. Even a computable
upper bound on n in §1 is insufficient
to stop at exactly the true number of
successes. The projections and thresholds
of [recognition](2026-12-14-sole-uniform-recognize.md)
and [the change of argument](2026-12-14-sole-uniform-prune.md)
are uniform. The enumeration and final
finite decision are uniform given the
three integers. A downward shift in
[the original route](2026-12-14-sole-uniform-pump-route.md)
would also have to lower a proof ceiling
for separate comparisons that do not
depend on the high index. The preceding
argument shifts upward for existence
with no ceiling and does not prove
that downward assertion. Can one bound
the effect of lowering a proof ceiling
on these separate comparisons? The
[general one-letter question](../research/questions/Q005.md)
is **open**.
