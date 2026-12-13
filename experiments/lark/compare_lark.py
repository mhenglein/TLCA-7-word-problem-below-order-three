"""A009. Use only well-formed raw terms, including positive T and nonnegative L."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "erasing"))
import compare as old

app, first, unary, const = old.app, old.first, old.unary, old.const
L, R, ROOT = ("L", 0), ("R",), ("o",)
INERT = {"X", "Z", "pair", "q", "o", "A", "O", "cycle"}


def repeat(op, n, v):
    for _ in range(n):
        v = op(v)
    return v


def diagonal(v):
    return ("pair", v, v)


def shift(n, v):
    kind = v[0]
    if kind in {"C", "W", "R"}:
        return v
    if kind == "L":
        return ("L", v[1] + n)
    if kind == "J":
        return ("J", v[1] + n, v[2])
    if kind in INERT:
        return ("J", n, v)
    assert kind in {"U", "K", "D"}
    shape = "x" if kind == "K" else v[1]
    power = repeat(lambda t: (t, t), n, "x")
    return (unary if kind == "U" else first)(old.fold(shape, power, lambda a, b: (a, b)))


def square(v):
    if v[0] in INERT:
        return diagonal(v)
    match v:
        case ("L", 0):
            return ("L", 1)
        case ("L", 1):
            return R
        case ("L", n):
            return ("J", 1, repeat(diagonal, n-2, ("q", n)))
        case ("R",):
            return ROOT
        case ("J", n, u):
            return ("A", n, u)
    return old.apply(v, v)


def orbit(t):
    while t[0] not in INERT:
        if t[0] == "K" or square(t) == t:
            return ("cycle", t)
        t = square(t)
    return ("O", t)


def apply(f, t):
    if f[0] in INERT:
        return ("pair", f, t)
    match f:
        case ("L", m):
            return shift(1, repeat(square, m, t))
        case ("J", n, v):
            return ("pair", v, repeat(square, n, t))
        case ("R",):
            return orbit(t)
        case ("U" | "D", a):
            if old.split(t)[0] == f:
                return old.apply(f, t)
            result = old.fold(a, t, apply)
            return const(result) if f[0] == "D" else result
    return old.apply(f, t)


def evaluate(t):
    match t:
        case ("app", l, r):
            return apply(evaluate(l), evaluate(r))
        case ("C", u):
            return const(evaluate(u))
        case ("T", n, u) if n >= 1:
            return shift(n, evaluate(u))
        case ("L", n) if n >= 0:
            return t
    return old.evaluate(t)


def parts(v):
    if v[0] in {"A", "J"}:
        return v[:2], v[2:]
    if v[0] in {"C", "O", "pair"}:
        return v[:1], v[1:]
    return v, ()


def expansion(v):
    match v:
        case ("X" | "Z", _, _):
            return old.equation(v)
        case ("A", n, u):
            return ("pair", u, repeat(diagonal, n-1, v))
        case ("q", m):
            return ("A", 1, repeat(diagonal, m-2, v))
        case ("o",):
            return ("O", v)


class Partition:
    def __init__(self, values):
        self.parent = {x: x for x in values}

    def find(self, x):
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def merge(self, x, y):
        a, b = self.find(x), self.find(y)
        if a == b:
            return False
        self.parent[b] = a
        return True


def same_value(s, t):
    return close(s, t, parts, expansion)


def close(s, t, parts, expansion):
    """Congruence closure with diagonal components for O (A009, section 6)."""
    if s == t:
        return True
    nodes, equations, todo = {}, [], [s, t]
    while todo:
        x = todo.pop()
        if x in nodes:
            continue
        nodes[x] = parts(x)
        todo.extend(nodes[x][1])
        rhs = expansion(x)
        if rhs is not None:
            todo.append(rhs)
            equations.append((x, rhs))

    classes = Partition(nodes)
    for x, y in equations:
        classes.merge(x, y)
    find = classes.find
    while True:
        changed, seen = False, {}
        for x, (label, children) in nodes.items():
            if children:
                key = label, tuple(map(find, children))
                changed |= classes.merge(x, seen.setdefault(key, x))
        graph = Partition({find(x) for x in nodes})
        for x in nodes:
            if x[0] == "pair" and find(x[1]) == find(x[2]):
                graph.merge(find(x), find(x[1]))
        # Snapshot components before merging results, since O terms can be nested.
        observations = [(x, graph.find(find(x[1]))) for x in nodes if x[0] == "O"]
        observed = {}
        for x, component in observations:
            changed |= classes.merge(x, observed.setdefault(component, x))
        if not changed:
            return find(s) == find(t)


def equivalent(l, r):
    return same_value(evaluate(l), evaluate(r))
