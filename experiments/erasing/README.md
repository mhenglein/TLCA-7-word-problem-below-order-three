# Test the erasing fragment

Run `python3.12 experiments/erasing/check.py` from the repository root. See the [coverage record](../records/E001.md).

In this directory, try this example with Python 3.12.

```python
from compare import app, const, equivalent, first, unary

x = "x"
D = first((x, x))            # D x y = x x
loop = app(D, D)
assert equivalent(loop, const(loop))
p = unary(((x, x), x))       # p x = x x x
pp = app(p, p)
assert equivalent(pp, app(pp, p))
assert not equivalent(pp, app(pp, const(p)))
```

Use a leaf `"x"` or a pair of shapes. The source constructors are `unary(shape)`, `first(shape)` for λx y.shape[x], `const(unary(shape))` for λx y.shape[y], and `app(f, t)`. For any closed t, `const(t)` also represents K t. The API assumes well-formed finite inputs.

This research implementation can hit Python recursion and memory limits. An exception or interrupted run gives no answer. Its [ground equations](../../notes/2026-12-13-constants.md) and [eraser cases](../../notes/2026-12-13-erasing.md) are ordinary mathematics. It does not compare arbitrary binary heads.
