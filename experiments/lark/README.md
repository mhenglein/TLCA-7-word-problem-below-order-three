# Test Lark with unary and erasing heads

Run `python3.12 experiments/lark/check_lark.py` from the repository root. The test prints finite counts. See the [proof candidate](../../notes/2026-12-13-lark.md) and [coverage](../records/E002.md).

From this directory use Python 3.12 as follows.

```python
from compare_lark import L, app, equivalent, first, unary

identity = unary("x")
k = first("x")
g = app(L, L)
r = app(g, g)
m = unary(("x", "x"))
loop = app(m, m)
assert equivalent(app(r, loop), app(r, app(loop, loop)))
assert not equivalent(app(r, k), app(r, identity))
```

In addition to L, use the [eraser input constructors](../erasing/README.md). The internal raw grammar also accepts `("L", m)` for nonnegative m and `("T", n, t)` for positive n on a closed raw t. Use only well-formed terms. Large trees may exhaust Python recursion or memory. An interrupted run gives no answer. The code is a research implementation and has no formal correctness proof.
