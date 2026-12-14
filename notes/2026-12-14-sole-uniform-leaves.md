# Every list of leaves after y

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](2026-12-14-sole-uniform-leaves-route.md) · [review](../reviews/sole-uniform-leaves.md)

**Ordinary theorem.** Given any finite
list of leaves V₁,…,V_d in {x,y},
take the single letter

    P x y=x (y V₁ … V_d).

There is one effective decision of
untyped βη conversion for any two
finite nonempty application trees
over that P. This includes inputs
with no normal form. The list is
fixed within a comparison.

* At d=0 the letter η-reduces to
  identity. At d=1 use [C118](../research/claims/C118.md)
  for x and [C008](../research/claims/C008.md)
  for y (Lark).
* At d=2 use [C119](../research/claims/C119.md)
  for x,x and [C122](../research/claims/C122.md)
  for x,y. At y,x and y,y use
  [the periodic value](2026-12-14-sole-uniform-leaves-period.md).
  In these two cases (P P) P
  contracts to P ((P P) P). To
  evaluate an application from it
  recognize the preceding argument.
  For each current argument there
  is a computable bound on candidate
  prefix counts. A separate check of
  the one-step cycle rules out two
  distinct counts in the y,x case.
* At d≥3 use [the four evaluations](2026-12-14-sole-uniform-leaves-bounded.md).
  They always pass here. Every spine
  operand is an original assignment,
  hence has level through J in each
  test. Only the first operator could
  be n₀, since no nonleaf returns
  zero. Thus no operator level
  exceeds J+1. In each nonempty
  list the new first indices are
  at most J, and the second indices
  are at most J as well. This
  includes a first x without using
  the more general [first-slot
  decision](2026-12-14-sole-uniform-two.md).

The same last argument allows many
compound slots. Other lists, in
particular at actual unbounded growth
with a leading y, require further
work beyond that direct test. Can
one recover both operands of a layer
through a repeated final argument?
The [general one-letter problem](../research/questions/Q005.md)
remains **open**.
