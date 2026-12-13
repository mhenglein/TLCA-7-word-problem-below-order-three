# Comparing applications with square iterates

Use Python 3.12 in this directory. No third-party packages are required. The [comparator](compare_transform.py) uses the existing closed abstraction and raw head tables with inert constants.

```python
from compare_transform import binary, K, equivalent

b = binary(1, 2)             # b x y = x (y y) y y
d = K, b
x = (b, d), d
y = (b, b), d
assert not equivalent(x, (x, d))
assert equivalent(y, (y, d))
assert not equivalent(x, y)
```

Write `binary(n, m)` for B x y = x Sₙ(y) followed by m separate copies of y. Here S₀(y) = y and Sₙ₊₁(y) = Sₙ(y) Sₙ(y). Use n ≥ 0 and m ≥ 1. Thus `binary(0, 1)` is W x y = x y y and `binary(1, 1)` is the head in [issue 54](https://github.com/mhenglein/TLCA-7-word-problem-below-order-three/issues/54). Use `K` for the first projection.

Combine any of these with pairs for application. Ordinary lambda terms are additional leaves. Represent each lambda by a singleton tuple and its bound variable by 0. Every abstraction must be closed in isolation. Thus `(0,)` is I. Bare binary heads and K are allowed anywhere in the outer tree. They cannot be inserted into an arbitrary ordinary lambda body. Use the [C012 specialization](../closed_binders/README.md) separately to supply the first input of any other proper binary atom as part of a G leaf.

The code implements a proposed comparison for this grammar. See [the direct checks](../records/E006.md) for finite evidence and limits. Resource failures and interrupted runs are inconclusive.
