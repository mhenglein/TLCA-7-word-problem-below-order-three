# Application reversal with Lark and erasers

Run `python3.12 experiments/flip/check_flip.py` from the repository root. The [coverage record](../records/E003.md) describes the finite inputs. The [proof candidate](../../notes/2026-12-13-flip.md) gives the proposed general argument for this fragment.

For an example, run Python 3.12 in this directory.

```python
from compare_flip import F, K, app, equivalent, unary

x = "x"
b = unary(((x, x), x))
w = app(F, app(K, b))
assert equivalent(app(w, w), b)
loop = app(b, w)
assert not equivalent(loop, app(K, loop))
```

Use the [eraser constructors](../erasing/README.md), `L` for Lark and `F` for λx y.y x. The internal raw grammar allows `("L", m)`, `("F", m)`, `("V", m, t)` and `("T", n, t)` with nonnegative m, positive n and closed raw t. Use only well-formed inputs. Python recursion and memory limits apply. An exception gives no result.
