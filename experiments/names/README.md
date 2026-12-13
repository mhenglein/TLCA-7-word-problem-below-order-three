# Failure certificates with variable names

From the repository root run `python3.12 experiments/names/check_names.py`. The test uses only the standard library and local sources. The [test record](../records/E008.md) explains the limits.

To check C K against K K, in this directory run

```python
from controls import C, K, projections
from names import forbidden, pattern

program = projections()
bad = forbidden(program)
assert pattern(program.read((C, K)), program.read((K, K))) in bad
assert pattern(program.read((K, 17)), program.read((K, 25))) in bad
assert pattern(program.read((K, 17)), program.read((K, 17))) not in bad
```

A word is an [atom](../states/blocks.py), a nonnegative variable index or a pair representing application. A state is a tag and a tuple of distinct names. Give [Program](names.py) the width of every tag, a tag of width zero for each input atom and a function from pairs of states to a state. Reserve tag `"v"` of width one for variables. The constructor calls the function only on canonical pairs and checks that the output names are distinct and selected from the input pair. At run time it uses the resulting finite instructions.

A pair pattern numbers the names in order of first appearance across **both** states. Membership in the set returned by `forbidden` certifies inequality by the [fixed-program argument](../../notes/2026-12-13-names.md). Absence means unknown. The [concrete checker](check_names.py) uses literal word witnesses to test six programs.
