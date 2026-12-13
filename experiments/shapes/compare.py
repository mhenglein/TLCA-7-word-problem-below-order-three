"""Finite comparison of words over P_A x y = (x x) A(y) x. See A055."""

from dataclasses import dataclass
from functools import lru_cache
from graphlib import CycleError, TopologicalSorter


type Shape = None | tuple[Shape, Shape]
I = None


def validate(tree, leaf):
    if leaf(tree):
        return
    if not isinstance(tree, tuple) or len(tree) != 2:
        raise ValueError("expected a leaf or an ordered pair")
    for child in tree:
        validate(child, leaf)


@dataclass(frozen=True)
class Atom:
    update: Shape

    def __post_init__(self):
        validate(self.update, lambda t: t is I)


type Word = Atom | tuple[Word, Word]
type Rep = tuple[Shape, Word]
type Vertex = tuple[Word, Shape, Word]


def plug(shape, leaf):
    if shape is I:
        return leaf
    l, r = shape
    return plug(l, leaf), plug(r, leaf)


def factor(t, s):
    """Return candidates for z with s = t composed with z. I is valid."""
    u, v = t, s
    while u is not I:
        if v is I:
            return
        u, v = u[0], v[0]
    if plug(t, v) == s:
        yield v


def spine(value: Rep) -> tuple[Atom, list[Rep]]:
    t, u = value
    args = []
    while t is not I:
        t, right = t
        args.append((right, u))
    while not isinstance(u, Atom):
        u, right = u
        args.append((I, right))
    args.reverse()
    return u, args


def update(p: Atom, value: Rep) -> Rep:
    t, u = value
    if isinstance(u, Atom):
        assert t is I
        return I, plug(p.update, u)
    return plug(p.update, t), u


@lru_cache(maxsize=8192)
def rank(u: Word) -> int:
    """Count extras on the exposed call, without constructing its state."""
    p, args = spine((I, u))
    if not args:
        return 0
    a = args[0][1]
    if len(args) == 1:
        return 1 + rank(a)
    extras = sum(not isinstance(w, Atom) for _, w in args[2:])
    if isinstance(a, Atom):
        return 1 + extras
    # After the step the extra a is non-bare, and so is A(b)
    # except when A is identity and b is bare.
    b = args[1][1]
    return rank((a, a)) + 1 + int(p.update is not I or not isinstance(b, Atom)) + extras


def prepare(left: Rep, right: Rep) -> bool | Vertex:
    t, u = left
    s, v = right
    if isinstance(u, Atom) or isinstance(v, Atom):
        return left == right
    for outer, inner, x, y in ((t, s, u, v), (s, t, v, u)):
        for z in factor(outer, inner):
            d, rest = 0, z
            while rest is not I:
                d, rest = d + 1, rest[0]
            if d > rank(x) - rank(y) + 1:
                return False
            return x, z, y
    return False


def obligations(vertex: Vertex):
    u, z, v = vertex
    p, xs = spine((I, u))
    q, ys = spine((z, v))
    if min(len(xs), len(ys)) == 1:
        if p == q and len(xs) == len(ys):
            yield prepare(xs[0], ys[0])
        else:
            yield False
        return
    while True:
        if len(xs) > 2 and len(ys) > 2:
            yield prepare(xs.pop(), ys.pop())
        elif len(xs) == len(ys) == 2:
            a, b = xs
            c, e = ys
            yield prepare(a, c)
            yield prepare(b, e) if p == q else prepare(update(p, b), update(q, e))
            return
        else:
            if len(xs) != 2:
                p, xs, q, ys = q, ys, p, xs
            a, b = xs
            yield prepare(a, ys.pop())
            changed = update(p, b)
            p, xs = spine(a)
            xs.extend((a, changed))


def compare(x: Word, y: Word) -> tuple[bool, int, bool]:
    """Return (equal, number of vertices, cycle found). No search cutoff."""
    for word in (x, y):
        validate(word, lambda w: isinstance(w, Atom))
    todo = [prepare((I, x), (I, y))]
    graph = {}
    success = True
    while todo:
        key = todo.pop()
        if isinstance(key, bool):
            success &= key
        elif key not in graph:
            tests = tuple(obligations(key))
            graph[key] = [t for t in tests if not isinstance(t, bool)]
            todo.extend(tests)
    try:
        TopologicalSorter(graph).prepare()
    except CycleError:
        return False, len(graph), True
    return success, len(graph), False


def equal(x: Word, y: Word) -> bool:
    return compare(x, y)[0]
