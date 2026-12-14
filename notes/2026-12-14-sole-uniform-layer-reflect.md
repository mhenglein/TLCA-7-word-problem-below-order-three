# Recovering an ordinary comparison in the separate system

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [values and projections](2026-12-14-sole-uniform-layer-values.md) · ordinary argument, part 2

Use part 1 throughout. Fix b≥h, M=b+h,
k=M+2 and N≥k+4. Take either specialization
Φ at floor N into an ordinary or separate
system. Use ordinary ceiling H≥N in the
target. Its separate ceiling, if any, is
arbitrary. The expressions to specialize
are in D_b. Only **pure** subterms have
a bound on all ordinary levels.

We will prove

    Φs = Φt  at H  implies  s = t  at H
    in the source separate system with ℓ=H−N.          (2)

In U the same r is used on the two sides,
arbitrary even in size and levels. This
qualifier matters when a special symbol
occurs hidden in the left child of a J.

## 1. Lists seen along the second argument

Write D_l(v)=D(q,l,N,Φv) at l=0,1
with q absent for G and r for U. For
l+t<N,

    X(Y^t D_l(v)) = n_{l+t}        in G,
                   σ^{l+t} r       in U.

Also Y^{N−l} D_l(v)=Φv. These are literal
operations, even at inactive B. Denote
ΦR(v) by the **list image**. It is
D₀(v) in G and J(r,D₀(v)) in U. At a
symbolic J(R(v),w), F gives Φw and E
gives the following.

| Specialization | Last slot | E at J(R(v),w) |
|---|---|---|
| G | y | D₁(v) |
| G | x | n₀ |
| U | either | D₀(v) |

Call the D entries **exceptional**.
At every other ordinary symbolic J
or B both projections when defined
are symbolic subterms under Φ, except
for the n₀ entry, which is pure.
At J(z,w) only F is defined.

No D_l(v) can equal a member of T_M.
Indeed at t=k the level in the display
exceeds M. All X,Y choices preserve
the bound on an opponent. This excludes
a list image as well, using F first
in U.

## 2. Disjointness and return

**Disjointness.** For nonpure s in D_b,
Φs has no representative in T_M.
Induct on the literal size of s.

A special value has too high a level,
and a list image is excluded above.
Use stripping at ordinary prefixes and
the two argument projections at B.
At a J with a literal J opponent use
its two literal children, with the
induction hypothesis on a nonpure one.
An inert head or an ambient R cannot
match J. The remaining opponent is an
active B(a,c) in T_M. Take F and E
on both sides. An exceptional outcome
is excluded by §1, an undefined one
by the opponent. A nonpure projection
is impossible by induction. Thus a,c
have pure representatives through b.
Replace them by those representatives.
This preserves activity and gives an
exposure with levels through b+h=M.
Its literal children now suffice as
in the J case. This use of the smaller
**syntax** of s avoids iterating a
bound on levels along left walks.

**Nonreturn in U.** No nonpure rigid s
in D_b has Φs equal to r. Suppose
otherwise. In the class of r there is
no member of T_M. Use the minimum
literal size of a representative as
a measure on rigid or value classes.
X,Y and prefix stripping strictly
decrease it when defined. L decreases
it at a J class with no B presentation.
All these facts hold because every
representative then admits the choice
to a proper literal subterm.

Starting at Φs we can reach r by
a nonempty sequence of such decreases.
Here is the construction by descent
on a nonpure expression.

* A special value strips to r. At R
  take F and then X to reach r.
  At ordinary positive prefixes strip
  and continue.
* At B choose a nonpure argument by
  X or Y. At a J without a B presentation
  take a nonpure child by L or F.
* At a J with a B presentation use E
  and F. An exceptional E gives D₀(v),
  whence X gives r. Otherwise at least
  one projection is nonpure. Indeed
  two pure projections would give a B
  representative through b, contradicting
  disjointness.

The construction would strictly decrease
the measure back to its starting class.
This proves nonreturn. In particular
the argument allows a parameter containing
any ambient separate symbols.

## 3. Recognizing the list

Each D_l(v) is disjoint from every
specialized symbolic expression in D_b,
with the one exception that in G
D₀(v) is itself a list image and can
match another list image. Equality
here and below is at the given ceiling.

Test X after t successive Y choices,
0≤t≤k. Starting with an ordinary B
or J on the symbolic side, Y continues
on a literal subterm unless it is
undefined, gives the n₀ entry or
takes an exceptional entry in §1.
A value stop prevents the next choice.
An exceptional Y is possible only
in U with final x. It enters D₀
at a **positive** distance t, where
its X has zero prefixes instead of
l+t. If X itself gives an exceptional
entry at the test t=k it is rigid and
cannot match the required level.

If the symbolic walk meets a list
image at distance t, in G its X is
n₀, forcing l=t=0. In U with final x
its X is D₀. This cannot equal a
positive prefix and cannot equal r
either, since X of that D₀ gives r
by a strict size decrease. In U
with final y its Y gives D₀, whose
X is r instead of σ^{l+t+1}r. Here
we can use the next test also at
t=k since k+2<N.

Otherwise the test at k sees an
ordinary symbolic subterm or n₀.
A special value has level ≥N. An
ordinary stack or a pure term has
level through b. To have the required
count l+k in U, an ordinary prefix
would need a nonpure stripped argument
equal to r, contrary to §2. This
proves the assertion. It follows
also that in U a list image can
match only another list image. At
an ordinary J or B take F, which
would have to give D₀ on a symbolic
subterm. At a matching pair of list
images use Y^N, preceded by F in U,
to recover the operands. Two special
values match precisely at the same
offset. Against an ordinary prefix
of that high count in U use §2 again.

In particular an exceptional projection
at a non-list rigid expression can match
only the same kind of exceptional
projection in another non-list expression.
The two J(R(–),–) forms then recover
both operands by F, and by E followed
by Y^{N−1} in G or Y^N in U.

## 4. Reflection at the fixed ceiling

Prove (2) by induction on an actual
common reduct of Φs,Φt.

* At two pure terms the ordinary proof
  suffices. Ordinary terms reduce using
  only ordinary syntax and the same
  ordinary ceiling. A mixed pure and
  nonpure pair is excluded by §2.
  The cases of special values and
  ordinary prefixes follow from §3
  and induction after stripping.
* At list images use the choices in
  §3 on the common reduct, giving an
  actual smaller common reduct of the
  operands. Indeed F,E when defined
  commute with reduction up to forward
  reduction of their results. At a
  root opening this follows literally
  from (1) in part 1. Use induction
  and the R constructor.
* At two ordinary rigid roots a
  surviving B gives smaller common
  reducts of its operands. At a common
  J take the two literal exposures.
  Every B opened here is active in
  the source. At h_c opposite zero
  this uses N+c≤H. Otherwise the
  ordinary guard is unchanged. Its
  children specialize literally and
  remain in D_b by the nonpure bound.
  Apply induction to the two smaller
  common reducts and restore the
  openings. An inert constant can
  match only itself.

This proves (2). In the other direction
we can specialize such an equality at
any admissible floor, on **any** new
parameter. Only the equality in the
separate system is used for this change.

In [part 3](2026-12-14-sole-uniform-layer-ceiling.md)
the comparison can use one more equation
level. We will need the rank version
of (2) to bound the ordinary levels in
a whole proof.
