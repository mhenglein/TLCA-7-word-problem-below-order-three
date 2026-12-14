# Review of the complete list of leaves

14 December 2026 · [issue 236](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/236) · [route](../notes/2026-12-14-sole-uniform-leaves-route.md) · base `21b6994f3605ed95767a1974b4c7993c79f4f867`

## Result

[Every list of leaves](../notes/2026-12-14-sole-uniform-leaves.md)
after y admits a uniform βη decision
for P x y=x (y V₁ … V_d), including
divergent inputs. The complete dispatch
uses neither a tie classification nor
the earlier multi-stage proof for a
first x. This is an ordinary result.

For comparison the repository already
treats [copies of x](../research/claims/C119.md),
[an initial x,x](../research/claims/C120.md),
[x,y](../research/claims/C122.md)
and [Lark](../research/claims/C008.md).
The [source audit](../sources/bibliography.md#right-headed-loops-and-repeated-arguments)
describes the limits of the earlier
literature checks. No priority claim.
The new steps here address a first y
and simplify longer lists.

## Independent readings

[Periodic cases](../notes/2026-12-14-sole-uniform-leaves-period.md)
SHA-256 `4636f263a02581d4d972edadeb4368b535597d3ef8fc82a6e899c5ecec06193f`.

* §§1–3 **PASS**. The two T equations
  and auxiliary finite comparison apply.
  In the x case an odd cycle of length
  greater than one exposes a stack.
  The one-step cycle needs a separate
  observation. In the y case a rigid
  predecessor at T gives a stop.
  Uniqueness and termination give a
  result independent of the representative.
* §§4–5 **PASS** assuming §§1–3.
  The longest recursion in the layer
  table for x is from (n_j,n₀), j>0,
  through (n₀,n_j) and (K_j,n₀)
  to (n₀,K_j). For y the positive
  diagonal uses T directly. At two Ω
  the layer gives J(E,Ω). The image
  test and stack clauses cover all
  arguments of the periodic value.
  Both word implications use [C121](../research/claims/C121.md).

## Computations

Run `python3 experiments/sole_uniform/leaves.py`.
[Source](../experiments/sole_uniform/leaves.py)
SHA-256 `1187ec17a571a62559d30cc5c94eed79270a59a4e6fb7ee503ac0b9c35e818f4`,
using [layer.py](../experiments/sole_uniform/layer.py)
`fd2d5356083f637de88bf5105be9cbb9680e78dc47215a081a7c31d27e70b9c9`.
[Output](../results/sole-uniform-leaves.json)
`934a138502c00b172c54f99c585865c275ae6b6b8248501cc2fb10b226f4affb`
on Python 3.12.4.

See [limits](../experiments/sole_uniform/README.md#all-leaf-lists-and-the-two-periodic-cases).
A traversal of the actual B terms
confirmed all 4,104 maxima, including
a failing example. The third-product
C case occurred at all eight length
three lists on two zero stacks.
The tests of the periodic formulas
give 1,764 finite joins per letter
and 252 separating observations per
letter for distinct counts. The
finite experiment does not test
arbitrary reductions to normal form
or decide the whole word problem.
No fresh reproduction or new Lean
theorem is claimed.

## Combined check and next question

The third reader checked [the bounds](../notes/2026-12-14-sole-uniform-leaves-bounded.md)
`d1b290c86de9e4f40545c8d2dadac19947d17a347b31e6c3162d07229a7d2be6`,
[the dispatch](../notes/2026-12-14-sole-uniform-leaves.md)
`aca2a2cf3baff64c7b8d03da9a570b20c82322548341d39c773429b45f2e5d99`
and the source and counts without
rerunning. **PASS** including the extra
C openings, unary paths and the
depth-five single-loop check.
Clarified the dependency of the
candidate bound on the current
argument. Final dispatch
`0707e4de601367989c7a4634c5d0a576f414584e5983c3ab2da4462b159d9c03`.

Can the result on [two final slots](../notes/2026-12-14-sole-uniform-layer.md)
admit arbitrary repetitions of the
last argument with unbounded growth
in the earlier slots? The [general
question](../research/questions/Q005.md)
remains **open**.
