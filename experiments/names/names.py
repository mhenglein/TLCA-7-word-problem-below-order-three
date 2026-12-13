"""C022. Saturate patterns of shared names, without a fixed alphabet of variables."""

from collections import defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "states"))
from blocks import Atom, fold


def normalize(*states):
    """Canonicalize names across one whole record. Keep a map back."""
    index = {}
    pattern = tuple((tag, tuple(index.setdefault(i, len(index)) for i in names))
                    for tag, names in states)
    return pattern, tuple(index)


def pattern(*states):
    return normalize(*states)[0]


@cache
def matchings(m, n):
    """All identifications of n distinct right names with m distinct left names."""
    def extend(prefix, limit):
        if len(prefix) == n:
            yield prefix
            return
        for i in range(limit+1):
            if i not in prefix:
                yield from extend(prefix+(i,), max(limit, i+1))
    return tuple(extend((), m))


def join(left, right):
    """Keep two canonical records intact, choosing every possible overlap."""
    m = len({x for _, xs in left for x in xs})
    n = len({x for _, xs in right for x in xs})
    if not m or not n:
        yield left + right
        return
    for rename in matchings(m, n):
        yield left + tuple((tag, tuple(rename[i] for i in names)) for tag, names in right)


class Program:
    """States are (tag, names). The distinguished tag 'v' stores the variable."""

    def __init__(self, widths, atoms, instruction):
        self.widths = dict(widths)
        self.atoms = dict(atoms)
        if self.widths.get("v") != 1 or any(type(w) is not int or w < 0
                                            for w in self.widths.values()):
            raise ValueError("invalid slot widths")
        if any(not isinstance(a, Atom) or self.widths.get(t) != 0
               for a, t in self.atoms.items()):
            raise ValueError("atom labels must have no slots")
        self.rules = {}
        for t, u in product(self.widths, repeat=2):
            for x, y in join((self.example(t),), (self.example(u),)):
                tag, slots = instruction(x, y)
                if (self.widths.get(tag) != len(slots) or len(set(slots)) != len(slots)
                    or not set(slots) <= set(x[1]+y[1])):
                    raise ValueError("illegal output instruction")
                self.rules[x, y] = tag, tuple(slots)

    def example(self, tag):
        return tag, tuple(range(self.widths[tag]))

    def apply(self, x, y):
        if not x[1] and not y[1]:
            return self.rules[x, y]
        key, names = normalize(x, y)
        tag, slots = self.rules[key]
        return tag, tuple(names[i] for i in slots)

    def read(self, w):
        def leaf(t):
            if isinstance(t, Atom):
                return self.atoms[t], ()
            if type(t) is not int or t < 0:
                raise ValueError("invalid name")
            return "v", (t,)
        return fold(w, leaf, self.apply)


def facts(program):
    dot = program.apply
    reachable = {("v", 0)} | {(t, a.arity) for a, t in program.atoms.items()}
    while True:
        before = len(reachable)
        for (t, d), (u, _) in product(reachable, repeat=2):
            for x, y in join((program.example(t),), (program.example(u),)):
                reachable.add((dot(x, y)[0], int(d == 2)))
        if len(reachable) == before:
            break
    states = {program.example(t) for t, _ in reachable}
    moves = set()
    for a, tag in program.atoms.items():
        for x in states:
            first = dot((tag, ()), x)
            if a.arity == 1:
                moves.add(pattern(first, fold(a.body, lambda _: x, dot)))
            else:
                for y in states:
                    for p, q in join((x,), (y,)):
                        target = fold(a.body, {"x": p, "y": q}.__getitem__, dot)
                        moves.add(pattern(dot(first, q), target))
    todo = list(moves)
    while todo:
        record = todo.pop()
        for arg in states:
            for x, y, u in join(record, (arg,)):
                new = pattern(dot(x, u), dot(y, u))
                if new not in moves:
                    moves.add(new)
                    todo.append(new)
    return reachable, moves


def forbidden(program):
    """Complement of the least closed set of possible pair patterns."""
    reachable, moves = facts(program)
    states = {program.example(t) for t, _ in reachable}
    ready = {t for t, d in reachable if d}
    dot = program.apply
    pairs = {r for p, q in product(states, repeat=2) for r in join((p,), (q,))}
    backward = defaultdict(set)
    for move, other in product(moves, states):
        for x, u, y in join(move, (other,)):
            backward[pattern(u, y)].add(pattern(x, y))
            backward[pattern(y, u)].add(pattern(y, x))
    for p, q in pairs:
        if p[0] in ready or q[0] in ready:
            fresh = "v", (len(set(p[1]+q[1])),)
            backward[pattern(dot(p, fresh), dot(q, fresh))].add((p, q))

    possible = set()
    todo = {(program.example("v"),)*2}
    while todo:
        r = todo.pop()
        possible.add(r)
        todo.update(backward[r] - possible)
        for s in possible:
            for p, q, u, v in join(r, s):
                for x, y in [(dot(p, u), dot(q, v)), (dot(u, p), dot(v, q))]:
                    pair = pattern(x, y) if x[1] or y[1] else (x, y)
                    if pair not in possible:
                        todo.add(pair)
    return pairs - possible
