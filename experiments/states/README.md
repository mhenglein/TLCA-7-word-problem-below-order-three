# Verify failure with a fixed table

From the root run `python3.12 experiments/states/check_states.py`. See [E007](../records/E007.md) for the inputs and limits. The test needs only Python and the repository's [direct lambda contractions](../closed_binders/check_binders.py).

For a small example, in this directory run

```python
from blocks import forbidden
from examples import P, D, growing

t = growing()
assert (t.value((P, P)), t.value((D, D))) in forbidden(t)
```

Here P x = x x x and D x = x x. Words use a nonnegative integer for a variable, an `Atom` for a proper combinator and a pair for application. Atom bodies are trees with argument names `"x"` and, for binary atoms, `"y"`. The input table specifies the number of states, the mapping of atoms, variable prefix and repeating cycle, and a total operation on numbered states.

[blocks.py](blocks.py) implements the [fixed-table test](../../notes/2026-12-13-states.md). It returns all certified unequal pairs of reachable states. Absence means **unknown**, even when one has tried many tables. The [examples](examples.py) include an unequal pair for which every such table must fail. The proof of this limitation is separate from the program.

[check_states.py](check_states.py) builds literal witnesses and tests the negative conditions directly. It also checks every candidate relation for the smallest carriers and compares examples with common reducts. These checks exercise the implementation. They are finite, and this Python program has no kernel verification.
