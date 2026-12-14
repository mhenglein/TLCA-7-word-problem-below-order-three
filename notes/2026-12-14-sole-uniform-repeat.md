# Arbitrary repetition of the final argument

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-repeat-route.md) · ordinary proof

**Theorem.** Given a single binary
letter

    P x y=x (C e f … f),       C=y V₁ … V_k,

with s≥1 final copies of f and
(e,f)=(x,y) or (y,x), decide
unrestricted βη conversion of any
two finite nonempty trees on P.
Assume k≥3 with all V arbitrary,
or k=2 with a nonleaf operator in V₁.
There is no growth or normalization
hypothesis. In particular the list
after an arbitrary first three slots
can be any list of leaves containing
both variables. Select the last run
and the leaf immediately before it.

We use the algorithm and bound of
[the two-slot decision](2026-12-14-sole-uniform-layer.md)
without change, with h still the
height of the whole argument A=C e f … f.
Here are the changed proof obligations.

## 1. All the repeated observations

In the ordinary and separate systems
of [part 1](2026-12-14-sole-uniform-layer-values.md)
the opening of B(a,c) is now

    J(…J(J(C(a,c),e(a,c)),f(a,c))…,f(a,c)).

The same proof of rigidity applies.
This is the only change to the
openings. Products, word representatives,
specialization, confluence and levels
all work as before. Each argument
still occurs literally. In particular
no prefix or suffix of the list D in
a product has to be expanded.

At depths j=0,…,s define P_j by

    P₀(J(l,v))=v,     P_{j+1}(J(l,v))=P_j(l),
    P_j(B(a,c))=f(a,c)   for j<s,
    P_s(B(a,c))=e(a,c).

All other cases are undefined.
Put F=P₀,E=P_s. Use X,Y as before
for the positions of x,y respectively.
At B these are genuine argument
projections even when inactive.
At every J notice that the depth
**decreases** when passing to a
child. Thus every defined P_j
takes a proper literal subterm.
An opening maintains every P_j
literally at the root, and reduction
anywhere preserves definedness and
reduces the result when defined.
Consequently the choices are
available on classes with the
same size and level properties.
If a class has a B representative,
all P_j for j<s have the same value
on that class.

## 2. Lists and the risk of reaching the parameter

Use the floors, bounds and D_l(v)
of [part 2](2026-12-14-sole-uniform-layer-reflect.md).
A list image is still D₀(v) in G
and J(r,D₀(v)) in U. The X,Y tests
at successive layers are identical.

Consider P_j of the image of an
ordinary symbolic J or B. If the
calculation does not meet R, it
gives a symbolic proper subterm or
is undefined. Otherwise there is
a chain of t literal J nodes before
R(v), 1≤t≤j, reached by taking
their left children. Then

* in G the result is D₁(v) for
  final y or n₀ for final x. Indeed
  on the list image D₀(v) it asks
  for P_{j−t}, with j−t<s,
* in U the result **at depth t**
  is D₀(v). Greater depths could
  inspect r itself.

Whenever using a depth j≥t in U
test depth t first. In the following
arguments we need no assumption on
the contents of r.

**Disjointness and nonreturn.**
For disjointness from T_M use
part 2 §2. In the case of a J
against a B in T_M, if P_s reaches
a list image in U use P_t. The
D₀(v) obtained is impossible from
T_M. In G the only new outcomes
are the fixed zero or D₁(v), also
covered by the same proof. Otherwise
both X and Y calculations have
the ordinary symbolic alternatives,
so the replacement of a B opponent
by one with pure arguments through b
is valid. Similarly in the U
nonreturn proof, at a J having
a B presentation, if the special
position occurs take P_t and then
X. This returns directly to r by
strict size decreases. The remaining
cases are unchanged. This proves
both assertions before we use any
recognition of lists.

### Recognizing D₀ and D₁

Repeat the test X after i choices
of Y from D_l(v), up to the k of
part 2 (unrelated to the length of C).
All bounds in this paragraph use
that earlier k. We explain why in U
one can test the required X and Y
despite possible access to r.

At a step with a non-list symbolic
opponent, suppose an R(u) occurs
at depth 1≤t<s of its literal J
chain. Then P_t there gives D₀(u).
On the list side it gives

    σ^{l+i}r                       for final x,
    D(r,l+i+1,N,Φv)                for final y.

For final x this fails by the prefix
count, or when l+i=0 by the strict
decrease X(D₀(u))=r, which precludes
D₀(u) equal to r. For final y it
fails because X distinguishes count
zero from l+i+1. The next list
position exists even at the last
test by N≥k+4. Thus this early R
is impossible. At exactly t=s
the earlier exceptional E test
applies without change.

In G the same pair of possibilities
for E as in part 2 holds at **every**
depth t through s. On reaching the
list image itself as a new position
the original tests for X or Y at
that root still hold. Thus the walk
and all exclusions of part 2 §3
are justified. This proves disjointness
of D₁ in G and D₀ in U from every
specialized symbolic term from D_b.
It also proves that a list image can match
only another such image. The induction
for fixed reflection in part 2 §4
works verbatim using the actual
P_j operations on the common reduct.

### Using a B presentation

Here is a useful consequence at
the **same** ceiling. Consider the
image of a symbolic J which admits
a B presentation. A literal chain
to an R at depth 1≤t<s is impossible
in U and in G with final y. Indeed
P_t gives D₀ or D₁ respectively.
But it must agree with P₀, which
is an ordinary symbolic image.
This contradicts recognition just
proved. In G with final x, P_s at
such a chain simply gives n₀.

Thus for a non-list symbolic J or B
with a B presentation, both X,Y
have symbolic expressions as in
part 2, except in exactly this
remaining situation. The symbolic
term is

    J(…J(R(v),w_{s−1})…,w₀)

with s applications and P_s giving
D₀(v) in U or D₁(v) in G with final y.
Call this the exceptional case. Each
P_j, j<s, gives the image of w_j.
Two equal images with B presentations
and non-list symbolic roots are either
both exceptional or neither one is.
Otherwise P_s would match a D₀ or D₁
of the indicated kind with a symbolic
image. This last test can use the
larger ordinary ceiling H+1 for both
the equality and the presentations.

## 3. Proof rank

Use [part 3](2026-12-14-sole-uniform-layer-ceiling.md)
with one change. The B rule costs
**s+1** above the larger of its two
premises. J still costs one. Every
finite common reduct still gives
a proof. At rank n each P_j leaves
a proof of rank at most

    max(0,n−j−1).

At a J proof use one unit on the
way to the right at zero or the
left at a positive depth, continuing
with one lower depth on that left
pair. A B proof already supplies
both bounds with room to spare
at j<s. Equal classes stay equal.
In particular all the shorter-rank
claims using X,Y remain valid.

In moving a proof to the separate
ceiling first handle the pure,
prefix, list and equality cases
of part 3. Then use the following
order on the remaining proofs.

* At a J proof use its own two
  smaller proofs, irrespective of
  any B presentation in the old
  classes. The actual children of
  the two exposures specialize
  literally.
* At a B proof at rank n≥s+1, both
  sides have B presentations modulo
  the old ceiling. For a nonexceptional
  pair use the restoration of part 3
  on the symbolic X and Y, including
  the possible n₀. The two transferred
  premise ranks are at most n−s−1,
  sufficient to restore the B rule.
* At an exceptional pair use P_j for
  j<s directly on the B presentations
  for all the w_j pairs. Each has
  rank at most n−s−1. At P_s use
  its premise and the remaining Y
  choices to reach the two v. Their
  rank also is at most n−s−1. Use
  induction on all these pairs.
  Rebuild R at cost one, then the
  s J nodes at cost s, giving total
  rank at most n. This argument works
  even for n=s+1.

Only the second and third cases use
the B presentation here. At positive
rank it need not exist under the
**old** ceiling just from a comparison
made under the new one. Its existence
comes from the selected proof rule.
This proves the rank transfer at
all s.

## 4. The same four types of mark

Use [part 4](2026-12-14-sole-uniform-layer-retain.md).
Here are the changes for its three
assertions.

* L uses the rank transfer in §3.
  The two unmarked representatives
  are small as before. At a B proof
  their X,Y are literal subterms,
  hence small, and have smaller proofs.
* For M against a mark, the mark
  supplies a B presentation under
  the comparison ceiling. List images
  cannot agree with such a mark,
  by the same level and rigid child
  tests. Apply §2 at that ceiling.
  An exceptional result would be rigid,
  where the mark has a stack or a
  positively prefixed nonstack.
  Consequently the high argument can
  again come only from h_{j−N}.
  Other symbolic ordinary levels
  here are bounded through b. As
  before recover equality of parameters
  at the old ceiling by P at smaller
  rank, or by projection at zero,
  then use L at the current rank.
* For M at an ordinary J with an
  unmarked small opponent, use the
  actual exposures when the classes
  agree or the rule is J. Only at
  the B proof use §2. This is a
  presentation on the first side at
  the old ceiling. In the exceptional
  case the projections P_j, j<s, give
  small representatives opposite all
  w_j and P_s followed by the remaining
  Y choices gives one opposite v.
  All are actual subterm choices on
  the small side. Apply M and rebuild
  R and the entire J chain at the
  lower floor. Otherwise use the old
  reflection on the B presentation
  as in part 4. Literal B, prefix and
  list cases still use only proper
  subterms and rank-nonincreasing
  projections.
* The proof of P and the transfer
  of a literal J for a mark are
  unchanged. All B arguments can be
  recovered at smaller rank. The
  level bound for the symbolic
  opening of a mark is unchanged
  since h already includes the
  entire spine.

We therefore have both the rank-zero
inclusion of success sets and the
consequence of a plateau for each
H. In particular extra copies do
not require more types of questions.
The finite translation of [part 5](2026-12-14-sole-uniform-layer-finite.md)
needs only rigidity of the final
operator and the path at a nonstack
second argument. Both still hold.
This proves the theorem.

The [checked two-slot nonreturn
lemma](SoleUniformLayer.lean) used
the earlier single-copy hypothesis
on the cross law. We do not apply
it to a repeated slot. The ordinary
argument of §2 supplies the change.
Can the rigidity requirement on C be
removed when k=2? The [general
question](../research/questions/Q005.md)
is **open**.
