# Exact recovery at a large first input

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [alignment](2026-12-14-sole-uniform-duo-alignment.md) · ordinary proof, part 5

**Lemma.** At a=n_p in the ground
pass, or a=σ^p r in the unary
pass with the fixed ground
restriction, equality

    A(a,v) ≡ A(a,w)

implies equality of v,w for
all sufficiently large p,
effectively. In the unary pass
r is any rigid argument. Use
full openings in the varying
pass for exclusions, actual
projections at the working
ceiling to identify two
nonstack ends.

## 1. Large positive stack ends

Two nonstacks are read literally
by F. In the ground pass a
positive stack n_j above 2J₀
separates from zero and from
any other stack by part 2. For
a match with a nonstack b the
latter must be rigid. Write

    u=H_j(V(a,n_j)).

By part 1 the match would give

    b ≡ Q_j(f_j(u)),    u ≡ J(b,V(a,b)).

Hence L² u ≡ f_j(u). This
would be a run H_j at a shift
of two into a run H_j, excluded
by part 4 for j sufficiently
large, independent of p.
Compute b₀ above 2J₀ also
covering the finite onset of
this last test. In the unary
pass simply take b₀ covering
the fixed stack bound.

## 2. Bounded stacks

For 0≤j≤b₀ set

    T_j=V(a,n_j),     W_j=strip(n_j acting on T_j).

Here strip removes prefixes.
All T_j are nonstacks. In
particular W₀ is the stripped
T₀. In every case L of the
layer is W_j. We show W_j
pairwise distinct and also
exclude a particular recurrent
presentation of W_j.

Use the [first x path](2026-12-14-sole-uniform-terminal-trace.md)
in V with d=2. Start with 2j
left choices, reaching stripped
T_j. Use L if the operator
subtree contains x, stopping
at its product instead if
that operator is high. Here
high means the value a or a
chain of zero prefixes on it.
If only the operand subtree
contains x then

* at a stack operator n_s
  take 2s left choices,
* at a nonstack operator
  σ^s t take F and 2s left
  choices, stripping the
  intermediate prefix if needed.

If this operand is high,
stop one left choice early
at the high action for s>0.
At s=0 on a nonstack operator
stop on the high right value.
A zero stack simply adds a
prefix. Treat chains producing
a high result together when
using these instructions.

These are actual paths. At
a high stack operand reached
through a last layer the first
spine product is a positive
stack action. Its stripped
result is precisely the L
child of Q. At a high prefix
the first product is the
exposed high action itself.
All other crossed operands
containing x are nonstacks.
The only designated square
with a high operator is covered
by the endpoint rule. For
the unary exclusions the
needed mixed rules are on
indices within the fixed
bound, at least 2h+4.
Subterms with y alone give
only n_j or low stacks through
h when stacks. At any right
turn the left child is a fixed
low term obtained from y's
alone. At the F choices taken,
other than a terminal high
child, the immediate right
count is through h+1. Count
a chosen F followed by
stripping as a separate right
walk.

Use length bound

    m₀=(h+3)(2(b₀+h+2)+2).

As in [the path count](2026-12-14-sole-uniform-terminal-trace.md#2-the-counts-separate-j)
the number of F choices and
the number of initial L choices
together distinguish j. For
positive j nonleaf y-only
operators are exactly the right
turns. The initial count starts
with 2j, with all contributions
before the first turn or end
nondecreasing. At zero the
nonleaf y-only right combs
lose their turns. If no turn
is lost the initial count
strictly decreases. An early
stop at zero only omits single
y operators from a high chain.

## 3. A recurrent path at a nonstack match

Suppose A(a,n_j) agrees with a
layer on a nonstack z. Again
z must be rigid, and

    L W_j ≡ z,         z ≡ F A(a,n_j).                     (1)

For j>0 this gives z ≡ Q_j(f_j(W_j)).
Take L then 2j left choices
to stripped V(W_j,n_j). For
j=0 write T₀=σ^c W₀ with
c≤h+1 by the count argument
in part 1. Thus

    z ≡ D(W₀,0,c+1,n₀).

Take 2c left choices to its
last layer. One L there gives
stripped V(σ^c W₀,n₀) by (2)
in part 1.

In either case follow the
first x of this V towards
the **opaque** parameter W_j.
Use the same instructions but
without high endpoints. At
an operator containing x use
one L. It is a nonstack. At
a y-only operator use the full
2s choices as in §2, with
initial F in the nonstack
case. Here the operand containing
x is always a nonstack. Thus
we reach W_j after stripping.
Again each F has fixed low
left child. Its result has
low count, through 2h+3
including the initial c. This
constructs a positive path
back to W_j from W_j by (1).
Its length is at most 3m₀ and
it uses at most h+1 rights.
Repeat on classes. This gives
an infinite comparison path
with the same right-turn
property. Every position still
has a path to a high endpoint,
using at most one more circuit
and then the path of §2.

## 4. Why the paths must agree

Compare two paths of §2 or
one such path against the
repetition of §3. Every choice
is on actual exposures.
An immediate high right endpoint
cannot match a low count on
a continuing right choice.
We give the remaining details
of [the path comparison](2026-12-14-sole-uniform-terminal-read.md)
with the new tests.

In the ground pass a fixed
low left child cannot reach
a high stack or a run within
4m₀+2 choices. Calculate all
of its bounded derivatives
under full exposure. Exclude
their finitely many stack
indices by increasing p and
apply part 4 §1 to these
terms for runs. This excludes
L against F. A run endpoint
cannot face continuation.
Follow its opponent's initial
left choices. At a right
turn take one more L to a
fixed low term, excluded also
at bounded shift by part 4 §1.
At a further run endpoint
use part 4 §2 at positive
shift. In an all-left repetition
use the same alignment test
at the positive period. It
suffices to use displacements
through 4m₀+2 throughout.

In the unary pass use the
test P_{t−2} of [the prefix
proof](2026-12-14-sole-uniform-final-y-prefix.md#2-a-path-which-attains-the-cost)
on a high action of level t,
with two slots. It uses only
two nonstack inputs in the
complete blocks and at most
h+2 right walks. From any
proper position we can thus
reach a prefix of count at
least p−2 on r with at most
3h+4 right walks. Part 1 §3
and its opening bounds apply
with this allowance too, since
(6h+9)g₀<g. Enlarge g₀ to
include all fixed low left
children. Take p>10g+4m₀+10.
Neither a fixed low child nor
r can do this, by the absolute
bound or the proper-subterm
bound at a minimum representative.
Thus L cannot face F. A high
action endpoint cannot face
L either, since its left child
is r. Against F take the right
child on both sides. A high
right endpoint already has
the wrong sort or count. On
a continuing right path follow
all subsequent L up to the
next turn or endpoint. At
a turn one more L gives a
fixed low term. At an action
one more L gives r. In the
repetition a next turn occurs
within one circuit since we
just saw a turn. Neither low
term nor r can supply the
later high test in the delay
of the first action, whose
final slot starts after at
least 2(p−2) left choices.

Thus the finite paths must
agree, and the infinite one
cannot match a finite one.
This proves the lemma. For
an ambient extra system in
the unary pass use collapse
for exclusions, except that
a bare special end is read
directly and cannot match
a stack end with rigid F child.
