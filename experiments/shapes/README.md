# Comparing arbitrary unary updates

Use Python 3.12 with no extra packages. From this directory run

```python
from compare import Atom, I, equal

p = Atom(I)       # p x y = (x x) y x
q = Atom((I, I))  # q x y = (x x) (y y) x

assert equal(((p, q), (p, p)), ((q, q), p))
assert not equal(((p, q), p), ((q, q), p))
```

The first two words contract to the same tree. In the second test the two states after contraction are a bare atom and a partial.

An atom takes an update tree. Use `I` (Python `None`) for a placeholder and a pair for each application. A word has atoms at the leaves and pairs for applications. Use `compare(x,y)` for the decision, number of reached vertices and a flag for any reachable cycle. The [procedure](compare.py) processes every obligation, including those after a mismatch. This makes the flag available even if another test already failed.

From the repository root run `python3.12 experiments/shapes/check_shapes.py` to reproduce [E009](../records/E009.md). The [witness check](check_shapes.py) bounds direct reductions to two steps per side in each enumerated corpus. The comparator itself has no step cutoff. It works on explicit finite trees and uses recursive Python functions. Large inputs can exhaust memory or Python's recursion limit. An exception gives no decision.

See the [mathematical argument](../../notes/2026-12-13-shape-decision.md) for the exact family. The original problem includes other binary atoms and all proper unary atoms.
