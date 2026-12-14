# The cost of a hidden stack in two slots

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [orbits](2026-12-14-sole-uniform-duo-orbit.md) · ordinary proof, part 3

Use part 1 with target n_k,
k>2J₀, stripping after choices.

## 1. Two costs

In each assignment

    X: x positive stack, y rigid
    Y: x rigid, y positive stack

look at occurrences of the stack
leaf as a right child in V.
Call one visible if the immediate
operator is rigid, hidden otherwise.
Its basic cost is the number of
left edges from the root of V.
A nonleaf has count one when
its operator is a literal stack,
zero otherwise. Put

* β equal to the least basic cost
  of a visible y in Y,
* α equal to the least cost of
  x in X, adding 1+β to its
  basic cost if hidden.

The bottom pairs x y and y x
ensure both costs are at most h.

In Y at n_i read n_i at cost β.
To reach the selected product
use L towards a nonleaf operator
and consecutive rights to a
nonleaf operand, a nonstack.
Take F at the visible product.
In X use the same recipe at a
visible occurrence. At a hidden
one the result is K(i,i) under
one prefix or Q_i(u). In the first
case take i−1 rights to Q_i.
Then F L gives f_i on a rigid
argument. Its i rights give
the Y evaluation just used.
This adds one left choice and
β more in Y. Thus this selected
readout costs α. A different
path entering the parameter
may be cheaper without the
safety hypothesis below. All these
paths exist at the working
ground ceilings since K(i,i)
and all unary names are active.
Use length bound

    q(i)=(2h+8)(i+3).

## 2. Safety

Write S_b for absence of a
path to n_k with at most b
left choices. Take b≤α,
vacuously at negative b.
Work with full openings.

1. A layer A(n_i,v) or
   A(σ^p u,v) on a nonstack
   v with S_b has S_b, for
   arbitrary i and for u with
   S_{b−1}, respectively.
   So do lists of such layers.
2. Q_j(u), j>0, has S_b if
   u has S_{b−1} and either
   j≠k or b≤β.
3. K(i,j) for i,j≥b+2 has
   S_b under the same condition
   on j. So does a nonstack
   of positive count acting
   on n_j with j≥b+2 under
   that same condition on j
   if its stripped operator
   has S_{b−1}.
4. In V with each variable a
   positive stack of index ≥b+2
   or a nonstack with S_b, the
   value has S_b if x=n_k implies
   b<α and y=n_k implies b<β.

Claim 4 also holds with one
stack below b+2 and the other
input a nonstack, including
stack zero. The evaluation
outside the stripped parameter
has measured indices through
2h+4. This uses the mixed
bound regardless of its prefix
count. With the parameter
opaque a term at this bound
cannot show k with b left
choices by part 1 §3. Any path
entering the parameter must
still obey its bound. Likewise
2 holds at small j since a
path from Q must use L to
enter its parameter or an
iterate of f_j.

## 3. Proof

As in [the earlier cost proof](2026-12-14-sole-uniform-final-y-cost.md)
impose maximum length r on
all paths. The opaque argument
works at every length. At r=0
the layer, Q, K and prefixed
product on a stack have rigid
stripped results. Prove 4 last
at each length.

For 1 at positive length F
gives v. L reaches the action
of v on V. At remaining budget
b−1 the operand V has S_{b−1}
by 4 at length r−1, since
b−1<α. This includes an
arbitrary first stack and
the low variant. For a
prefixed first input use its
stripped operator at b−1.
The action here is J on the
stripped v with possible
inserted layers on V. They
preserve the bound by 1 at
length r−1. This proves 1
using the input bounds only
through r−1. Thus more than r
layers on a rigid input block
all such tests with stack first
inputs. An arbitrary last layer
may serve as that rigid input.

For 2 take L or F in part 1
(1). For F apply 2 at length
r−1. Its new argument f_j(u)
has S_{b−1} there by 4 on
u,n_j at b−1 and 1 on the
layers. When j=k we have
b−1<β. At b=0 the argument
condition is vacuous.

For 3 at K there is at least
one outer layer. At the inner
end we need

    Q_j(H_j(V(n_{i−1},n_j)))

at length at most r−1. Use
2 there with 1 and 4 on the
argument at budget b−1. Both
indices are at least (b−1)+2
and the cost conditions hold.
For a positive prefixed operator
take L to the stripped operator
or F into its list. Its innermost
layer uses the same Q_j formula
with a nonstack first input
of smaller prefix count on
that stripped operator. Use
the same argument. All outer
layers preserve S_b by 1.

Finally verify 4 by tracing
a violation through the syntax
of V at length through r.

* Towards a nonstack operator
  charge one L. Towards a
  nonstack operand charge zero.
  Indeed 1 gives this implication
  for a positive stack operator
  or J and its right delay
  with a nonstack operator.
  Absence at budget b−1 on
  the stripped operator when
  present and b on the operand
  implies absence at b.
* A literal stack operand at a
  rigid operator can give that
  index directly. At a positive
  stack or prefixed nonstack
  operator, 3 precludes a path
  except when that operand is
  n_k at remaining budget at
  least 1+β, or a nonstack
  operator already failed its
  bound at one less. The lower
  bound on stack indices persists
  at smaller budgets.
* Relative to the assignment
  with the target variable a
  stack and the other rigid,
  making the other prefixed
  or a positive stack cannot
  make a hidden operand visible.
  A literal operator identical
  to the stack variable remains
  a stack. A nonleaf operator
  whose left child is that
  stack remains prefixed.
  These are all hidden cases.

Iterate on proper subtrees.
A nonstack leaf cannot supply
a violation. A stack violation
requires a right occurrence
with basic cost plus the charge
within b. For x this requires
α≤b and for y it requires β≤b,
since a hidden y costs at
least 1+β. This proves 4 even
when both variables equal n_k.
The induction is simultaneous
for all budgets through α.

## 4. Reading a run

In a complete positive block
on rigid z take L F and the
test in §1 on V(n_i,z). At
i=k this gives n_k within α
left choices and length q(k)
after entering V. At either
position of a block i≠k this
test after F fails if more
than q(k)+1 layers remain.
At the first position use 1
on z. At the second use 4 on
n_i,z including the low case.
Thus the test is confined to
the second position of block
k on sufficiently long initial
portions.
