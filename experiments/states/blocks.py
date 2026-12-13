"""Finite failure certificates for the four open-word rules. See C020."""

from dataclasses import dataclass
from itertools import product


def fold(tree, leaf, apply):
    if not isinstance(tree, tuple):
        return leaf(tree)
    left, right = tree
    return apply(fold(left, leaf, apply), fold(right, leaf, apply))


@dataclass(frozen=True)
class Atom:
    """A proper atom. Its body is a tree with leaves 'x' or (if binary) 'y'."""

    arity: int
    body: object

    def __post_init__(self):
        names = ("x",) if self.arity == 1 else ("x", "y")
        if type(self.arity) is not int or self.arity not in (1, 2) or not fold(
            self.body, lambda s: s in names, lambda l, r: l and r
        ):
            raise ValueError("expected a unary or binary argument tree")


class Table:
    """Number states from zero. Freeze the total operation and variable pattern."""

    def __init__(self, size, atoms, prefix, cycle, apply):
        self.prefix = tuple(prefix)
        self.cycle = tuple(cycle)
        self.atoms = dict(atoms)
        self.rows = tuple(tuple(apply(i, j) for j in range(size)) for i in range(size))
        if not self.cycle or any(not isinstance(a, Atom) for a in self.atoms):
            raise ValueError("expected a nonempty cycle and proper atoms")
        for values in (self.prefix, self.cycle, self.atoms.values(), *self.rows):
            if any(type(i) is not int or not 0 <= i < size for i in values):
                raise ValueError("state outside carrier")

    def variable(self, i):
        if type(i) is not int or i < 0:
            raise ValueError("expected a natural variable index")
        n = len(self.prefix)
        return self.prefix[i] if i < n else self.cycle[(i - n) % len(self.cycle)]

    def apply(self, i, j):
        return self.rows[i][j]

    def value(self, word):
        def leaf(a):
            return self.atoms[a] if isinstance(a, Atom) else self.variable(a)
        return fold(word, leaf, self.apply)


def facts(table):
    """Exact word triples (state, raised state, readiness) and head-step pairs."""
    # 2 = bare binary, 1 = otherwise ready, 0 = not ready.
    dot = table.apply
    seq = table.prefix + table.cycle
    triples = {(p, q, 0) for p, q in zip(seq, seq[1:] + table.cycle[:1])}
    triples.update((q, q, a.arity) for a, q in table.atoms.items())
    while True:
        added = {(dot(p, r), dot(u, v), int(t == 2))
                 for (p, u, t), (r, v, _) in product(triples, repeat=2)}
        if added <= triples:
            break
        triples.update(added)

    states = {p for p, _, _ in triples}
    steps = set()
    for a, q in table.atoms.items():
        for args in product(states, repeat=a.arity):
            env = dict(zip(("x", "y"), args))
            target = fold(a.body, env.__getitem__, dot)
            source = q
            for arg in args:
                source = dot(source, arg)
            steps.add((source, target))
    todo = list(steps)
    while todo:
        p, q = todo.pop()
        for s in states:
            record = dot(p, s), dot(q, s)
            if record not in steps:
                steps.add(record)
                todo.append(record)
    return triples, steps


def forbidden(table):
    """Largest valid failure relation on reachable states. Absence means UNKNOWN."""
    triples, steps = facts(table)
    dot = table.apply
    states = {p for p, _, _ in triples}
    probes = {(p, dot(q, table.variable(0)), tag) for p, q, tag in triples}
    possible = {i: set() for i in states}
    for i in table.prefix + table.cycle:
        possible[i].add(i)
    while True:
        before = sum(map(len, possible.values()))
        # App: combine related operators with all related arguments. Cache
        # each row image once per round, even if many operators can match q.
        for u, vs in possible.items():
            images = {q: {dot(q, v) for v in vs} for q in states}
            for p, qs in possible.items():
                target = possible[dot(p, u)]
                for q in tuple(qs):
                    target.update(images[q])
        for p, u in steps:
            possible[p].update(possible[u])
            for row in possible.values():
                if u in row:
                    row.add(p)
        for (p, u, a), (q, v, b) in product(probes, repeat=2):
            if (a or b) and v in possible[u]:
                possible[p].add(q)
        if sum(map(len, possible.values())) == before:
            return {(p, q) for p in states for q in states - possible[p]}
