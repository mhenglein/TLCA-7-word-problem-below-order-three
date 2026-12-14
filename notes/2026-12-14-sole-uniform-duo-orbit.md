# Large positive indices are determined by the right orbit

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [products](2026-12-14-sole-uniform-duo-products.md) · ordinary proof, part 2

Work in the full ground system
for exclusions. Strip prefixes
between choices in a path to
a stack. Set

    J₀=100(h+2)²,     r₀=2h+4.

## 1. Keeping a high pair positive

For j>J₀ impose the following
condition with 0≤r≤r₀. All
measured indices are through j.
At a K(a,b) with

    max(a,b)>j−r(h+1)

require min(a,b)≥r+2. Thus near
the top neither input can be
zero or one.

Starting with this condition at
r>0, one L or a consecutive
walk of F leaves the condition
at r−1. Here are the checks.

* In pure mixed evaluation with
  one positive stack n_i and
  one opaque nonstack, all new
  K pairs are diagonal. Indeed
  only two copies of that stack
  can meet directly. In further
  layers one again has a single
  positive stack or a zero with
  a nonstack, or two nonstacks.
  At zero any new pair is low,
  through h+1. Thus allow also
  such low pairs. A diagonal
  pair near the top automatically
  satisfies the condition on the
  minimum. The same checks work
  in a unary template, including
  every iteration of either orbit
  of part 1. Arguments are merely
  copied.
* In a K opening away from the
  specified top interval use
  the h+1 bound, leaving all
  new indices outside the new
  interval. In the top interval
  both stacks in the innermost
  layer are positive, of indices
  a−1,b. Any new pair there
  outside the preceding mixed
  cases uses these indices, each
  at least r+1. All introduced
  indices stay through j. Outer
  layers again use the mixed
  cases. There is no top edit
  at such a K.
* On a consecutive F walk a K
  is followed into its layers
  and then its orbit. There is
  no second unrelated K opening.
  U and S may return to an
  original subterm, where the
  argument starts again with
  its original bound. This gives
  the one loss for the whole
  walk.

In particular the condition
at r₀ excludes any stack above
j by paths with at most h+1
left choices, regardless of
the number of rights. The
same argument applies to the
templates on an inert rigid
parameter.

## 2. An observation far along the orbit

At Q_j(u) with j>0 take any
positive number t of rights
and then L. This gives

    f_j^t(u)=H_j(V(f_j^{t−1}(u),n_j)).

Taking j consecutive rights
recovers V with its original
count. The slot contains x y.
At this assignment x is rigid.
To reach the chosen x y, use
L at a nonstack operator
containing the chosen pair,
and enough F choices when
the chosen pair is in the
operand. Such an operand is a
nonstack, so the cost is the
stack index for a positive
stack operator or one plus
the count for a nonstack.
Thus at the chosen pair one
more F gives n_j. All these
openings exist at the full
ceiling. This is a fixed path
of length through

    P(j)=(h+4)(j+3)

after the initial t rights,
with through h+1 left choices.
No term substituted for u
is inspected.

Compare with Q_i(v) for i<j,
or a term on the zero orbit
of part 1 (2). Take t so large
that no part of the original
parameter is accessible in
P(j) further choices. This is
possible for the positive orbit
since each f_i inserts at
least one enclosing J or
named constructor. More
explicitly any path reaching
its opaque parameter must
take at least one choice.
A residual template still
uses that parameter opaquely.
Thus f_i^t needs at least t
choices. On the zero orbit
(2) the subsequent transition
from a Z of bounded index is
to a Z on the stripped result
of V(σ^c u,n₀), c bounded.
This stripped result contains
u only strictly inside its
term. Indeed the subtree x y
has nonstack value, and the
only way to obtain the bare
u after stripping in the whole
slot would be a comb of zero
operators on x. All other
products which involve u use
a J, K or unary name on their
stripped result. Each such
zero transition therefore also
inserts at least one constructor.
It takes at most h+2 rights
and intermediate layers retain
the parameter opaquely. One
choice can remove at most one
of the nested argument
boundaries in either orbit.
In particular examining a
bounded distance after t
rights allows treating the
original parameter as inert
for large t. A fixed finite
initial part of either orbit
has no effect on this test.

At j>2J₀ the empty-parameter
calculation of the opposing
orbit satisfies §1 initially
at bound max(i,J₀+1) for a
positive index or J₀+1 for
zero. This follows from the
mixed and low cases in §1
at every template iteration.
It cannot display j. Hence
an eventual Q_j orbit for
j>2J₀ excludes every other
positive index and the zero
orbit. For a larger competitor
interchange the two sides.
In particular the distinction
persists in any restriction.

## 3. Where the positive index comes from

Suppose a term agrees with a
term having eventual Q_j orbit,
j>2J₀. Follow F without
stripping, since all positions
on that orbit are rigid once
reached. We apply this only
when the initial segment too
has rigid results. On a finite
term a literal J returns a
subterm, and U or S eventually
returns its operand if the
choices can continue rigidly.
Thus an infinite such walk
must enter a K, Q or Z orbit.
The positive index comes
from a right K coordinate or
a Q index. It survives no
other way. In particular a
representative in ground T_i
forces j≤i.

For a symbolic image at bound
B the same conclusion gives
j≤B or j≥N. Indeed at a raw
or Y follow the lists through
the nonstack ends to their
original subterms, or to
the indicated stack orbit
at a stack end. At R_c(v)
this uses the actual end v
after N+c layers, allowing
the last positive or zero
exception. Its possible terminal
stack is ordinary through B
or special at least N. This
argument uses full openings
and terminates on the finite
symbolic expression.
