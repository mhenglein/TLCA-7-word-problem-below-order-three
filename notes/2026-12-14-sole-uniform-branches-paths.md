# Observing x and y along branches

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-branches-route.md) · ordinary proof, part 1

Take P x y=x A, A=y V₁ … V_d, d≥3.
Use the [ordinary and separate systems](2026-12-14-sole-uniform-layer-values.md)
and their ceilings. Replace the position
conditions of [the overlap proof](2026-12-14-sole-uniform-overlap-positions.md)
by the test below. We will still need
literal occurrences of both arguments
in the opening. There is no requirement
that any V_i be a leaf.

## 1. A finite test

Use addresses in the given tree A.
Concatenate L to go left, R to go
right. The empty address is ε.
Write A_v for the subtree at v.
A **visible path** starts at ε and
every step is taken at an application
whose left operand has left depth at
least three. Here left depth is the
number of consecutive left edges to
a leaf. Such an operand has rigid
result on every assignment, including
in the separate systems. Indeed after
one product we cannot get zero,
after two we have a nonstack and
after three a rigid term. A special
value after the first product gives
a nonstack at the next, too. Thus
at every step the current evaluation
is literally a J of the two evaluated
children. We can also allow any
additional syntactic test implying
this same property. The algorithm
here uses just the depth test.

Let O be the visible addresses ending
at literal leaves, and write λ(w)
for the label x or y there. A suffix
of a visible path from some vertex
need not itself be visible from ε.
That extra property will be specified
when needed.

At a nonempty vertex v call the
overlap sufficient if the pairs

    (λ(vw), λ(w))     for w,vw in O

include at least three different
ordered pairs. Write I(P) for the
set of proper prefixes of a path P,
including ε for a nonempty P.

Choose the following finite data.

1. Choose P_x,P_y in O with the
   corresponding labels. Put
   D=I(P_x) ∪ I(P_y).
2. For each z=x,y and nonempty
   v∈I(P_z), choose Q in O with
   vQ∈O and λ(vQ)=z. There is no
   prescribed label on Q.
3. For every v∈D including ε, and
   each z=x,y, choose an address
   U in O starting with vL and
   having label z.

Require sufficient overlap at **all
nonempty proper prefixes** of every
P, Q, vQ and U just chosen. The
witnesses w,vw used only for testing
overlap have no such requirement.
This is finite search. All steps
are tests on the original syntax.
In particular a failed test has
no implication for the equality
of two words.

## 2. Literal segments and shifts

For any a,c put S_v(a,c)=A_v(a,c)
on the visible paths. At v∈O it is
the indicated argument. At an internal
position on one of those paths it
is a literal J with children S_{vL}
and S_{vR}. In particular the opening
of B(a,c) to S_ε(a,c) keeps both
arguments literally. Hence the
confluence, product, specialization,
level and exactness proofs of the
ordinary and separate systems apply.
The two primary paths give injectivity
of B in both arguments at any ceiling,
using its openings or a surviving B.

If v has sufficient overlap and

    S_v(a,c) ≈ B(u,w),                                   (1)

all four arguments are equal as
classes at that ceiling. Indeed the
left side is a literal J with all
the common suffix observations, so
the right side must open. Each pair
equates one input of each layer.
Three distinct pairs connect all four.
No activity hypothesis on B(a,c)
is needed for this calculation on
the literal S_v.

Consequently every representative
of B(a,c) contains literal proper
subterms equal to a,c respectively.
At B use injectivity. At a literal
J follow the primary paths. If another
B appears before reaching the label,
use (1) at that prefix. Otherwise
the final literal subterm suffices.
There can be no other stop by the
persistent J path from S_ε.

For each v∈D the same assertion
holds for S_{vL}(a,c). Start at vL
and follow the rest of U from test 3.
If even the initial representative
is B, the shift vL is nonempty and
is a proper prefix of U. Indeed
neither of the two opposite labels
chosen in test 3 can be a prefix
of the other. Thus (1) applies at
this position and every subsequent
intermediate one. These subterm
assertions strictly decrease minimum
representative height.

## 3. Rank on a branching path

Work on classes at H and proofs
for H+1 [with cost one at every
rule](2026-12-14-sole-uniform-layer-ceiling.md#1-rank).
Write ≡ for equality at H. Suppose
there is a proof of rank n of
B(a,c) against literal T. For either
desired argument z, there is a proof
of rank at most max(0,n−1) against
a proper literal subterm of T. When
T=B(u,w) we may use its corresponding
argument. As in part 1 of the overlap
proof, use **old** classes for the
premises, even on a J proof exposing
a B for the first time.

For rank zero use §2 at H. At a
B rule use §2 for the two old
presentations. It remains to consider
a J proof.

### T itself is B

Follow P_z in the J proof on the
two actual openings. At a nonempty
proper prefix v the two current
terms represent the corresponding
literal S_v segments. If the classes
agree, all the remaining choices
give equal classes. If a B rule
occurs instead, apply (1) at H on
both sides. The first premise alone
then supplies the desired comparison
since all four arguments at each
overlap agree modulo ≡. If neither
event occurs, the path of J rules
itself gives the desired proof.
Each path has positive length.

### T is a literal J

First try to follow P_z on the
literal syntax of T. If there is
no B before the terminal position,
keep P_z. Otherwise let v be the
first proper prefix reached with
a literal B, say B(u,w). No other
intermediate stop is possible since
the proof gives equality at H+1.
Choose vQ by test 2 instead. The
B at v must be active at H+1.
Thus following vQ gives the desired
input of the first side and the
argument selected by Q of the B
on the second, a literal subterm of T.

Use the J rules for these positions
as long as available. If the classes
agree at an intermediate position,
the remaining comparison follows
by the literal J path on the first
side. If a B on the other side
must still open before reaching
the slot, this agreement with J
already ensures it is active at H.

Finally consider a B proof at a
nonempty proper prefix t of the
selected path. On the first side
(1) at H makes either argument
of the presentation agree modulo ≡
with the desired input. Thus we can
choose the premise by the second
side. Here are all cases.

* Before any literal B on T, the
  second term is a literal J
  subterm. Take either argument
  of its old B presentation using
  §2, by a new primary path in
  that subterm. This also handles
  the case when the selected path
  never switched.
* At the literal B itself take the
  corresponding operands by injectivity
  at H.
* After passing the literal B at v,
  t=vj for a nonempty proper prefix
  j of Q. The second term represents
  the literal S_j(u,w), since the
  intervening path from B was through
  its J spine or branches. Test 2
  and the overlap requirement on
  **Q itself** allow (1) at H.
  Either operand therefore agrees
  modulo ≡ with u.

This finishes the rank proof. The
only literal searches into T use a
primary path up to the first B, with
a possible restart on a J subterm
having an old B presentation. A switch
to vQ takes a literal operand of
the B at v and needs no further
search inside that operand.

Neither the position test nor this
lemma assumes a global interpretation
of a child choice as an input of
B. [Part 2](2026-12-14-sole-uniform-branches-cut.md)
checks the effects on the cutoff.
