# Comparing inputs in which each binary atom has a first argument

From this directory, use Python 3.12 to import [the comparator](compare_binders.py). No external packages are needed. Each pair denotes application and each singleton an abstraction. An integer is the number of binders between the variable and its binder. The innermost binder uses 0.

```python
from compare_binders import equivalent

M = ((0, 0),)             # M x = x x
A = (((1, 0),),)          # A x y = x y
W = ((((1, 0), 0),),)     # W x y = x y y
omega = M, M
assert equivalent((A, omega), omega)
assert not equivalent((W, omega), omega)
```

Use `equivalent` only on the grammar in the [mathematical note](../../notes/2026-12-13-closed-binders.md). A bare binary atom outside the left child of an application is rejected. The lower-level `equal_closed` accepts closed lambda terms in which every abstraction is closed, including redexes. Both input terms share one alphabet.

[The independent contraction check](check_binders.py) tests finite examples, including contraction inside abstractions. It uses substitution of de Bruijn terms, with no letter names or table. See [E004](../records/E004.md). A memory error, recursion limit or interrupted Python run is inconclusive.
