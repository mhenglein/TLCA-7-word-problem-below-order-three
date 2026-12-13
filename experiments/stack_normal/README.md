# Does this word have a normal form?

From this directory, run Python 3.12 with no extra packages.

```python
from stack import Atom, P, stack

a = Atom(("x", ("x", ("y", "y"))))
assert a.normalizes((P, P))
assert not a.normalizes((P, (P, P)))
assert a.weak((P, (P, P))) == 2
assert stack(2) == (P, (P, P))
```

Use ordered pairs for application. The body must contain both `"x"` and `"y"`. A word contains only the chosen atom `P`. Use a different `Atom` for a different body. A single word cannot mix them here.

- `weak` returns the [stack index](../../notes/2026-12-13-stack-domain.md) or `None` if no weak normal form exists.
- `normalizes` decides existence of a βη normal form of the lambda translation by the [binder tests](../../notes/2026-12-13-stack-normal.md). It does not construct the form. It uses a set of required tests inside each variable-headed term. The proof explains why order and multiplicity can be forgotten for this question.

The [program](stack.py) has no cutoff in its decision functions. Python can run out of stack, time or memory, including on small descriptions of large numbers. An exception or an interrupted process gives no answer. Never interpret it as `False`.

From the repository root run `python3.12 experiments/stack_normal/check_stack.py` with assertions enabled. Only the [reference reductions](check_stack.py) have explicit bounds. See [E010](../records/E010.md) for their interpretation.
