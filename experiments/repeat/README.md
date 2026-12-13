# Comparing freely passed repetitions

Use Python 3.12 from this directory. The [comparator](compare_repeat.py) needs only the standard library and the [closed abstraction table](../closed_binders/compare_binders.py).

```python
from compare_repeat import K, Tower, equivalent

w = Tower(4)            # W₄ x y = x y y y y
x = (w, w), w
assert equivalent(x, ((x, w), w))
assert not equivalent(x, (x, w))
assert equivalent((Tower(2), K), (0,))  # W₂ K = I
```

Each pair is application. Represent K by `K` and Wₘ by `Tower(m)`, with m ≥ 2. The optional height in `Tower(m, height)` abbreviates that many applications of K around the base. The tower with m = 0 has base K.

A singleton tuple is a lambda. In these ordinary leaves, every abstraction must be closed in isolation. Its bound variable is the integer 0. For example `((0, 0),)` denotes self-application as a function. Bare towers are allowed only in the outer application tree. To use a G leaf of C012, first compile it with [specialize](../closed_binders/README.md). In that separate syntax a binary atom uses indices 1 and 0. The comparison does not treat an arbitrary bare binary atom as a tower.

This implements a proposed procedure for a restricted class. [E005](../records/E005.md) specifies the independent tests and cutoffs. Recursion limits, resource failures and interrupted runs are inconclusive. No result for all mixed words follows.
