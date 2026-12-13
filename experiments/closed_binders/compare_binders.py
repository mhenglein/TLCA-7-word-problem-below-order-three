"""A014 on finite examples. Lambdas are singletons, applications are pairs.

De Bruijn index 0 denotes the nearest binder. Use equivalent for the stated
input grammar and equal_closed for terms in which every abstraction is closed.
"""
from dataclasses import dataclass


def specialize(term):
    """Give each binary leaf its first argument, starting with smaller inputs."""
    def fill(body, arg):
        if body == 0:
            return 0
        if body == 1 and arg is not None:
            return arg
        if isinstance(body, tuple) and len(body) == 2:
            return fill(body[0], arg), fill(body[1], arg)
        raise ValueError("invalid unary or unsupplied binary atom")

    if not isinstance(term, tuple):
        raise ValueError("expected a closed input")
    if len(term) == 1:
        return (fill(term[0], None),)
    f, t = term
    v = specialize(t)
    if isinstance(f, tuple) and len(f) == 1:
        b, = f
        if isinstance(b, tuple) and len(b) == 1:
            # v is closed, so no index shifts are needed.
            return (fill(b[0], v),)
    return specialize(f), v


# Internally a letter is its index in the definition list. The hole
# is the sole variable in a definition. All other values are inert.
HOLE = "z"


@dataclass(frozen=True)
class Constant:
    """A closed inert symbol with no rewrite rule."""
    name: object


@dataclass(frozen=True)
class InertCall:
    left: int
    right: int


def has_hole(v):
    return v == HOLE or (isinstance(v, tuple) and any(map(has_hole, v)))


def read(v):
    if isinstance(v, InertCall):
        return v.left, v.right
    if isinstance(v, tuple):
        return read(v[0]), read(v[1])
    return v


def plug(template, arg):
    if isinstance(template, tuple):
        return plug(template[0], arg), plug(template[1], arg)
    return arg if template == HOLE else template


def heads(bodies):
    """Least fixed point of all letter applications. None denotes bottom."""
    table = {(i, v): None for i in range(len(bodies))
             for v in [None, *range(len(bodies))]}

    def evaluate(t, arg):
        if isinstance(t, Constant):
            return None
        if t == HOLE:
            return arg
        if isinstance(t, int):
            return t
        f = evaluate(t[0], arg)
        return None if f is None else table[f, evaluate(t[1], arg)]

    while True:
        new = {(i, v): evaluate(bodies[i], v) for i, v in table}
        if new == table:
            return new
        assert all(t is None or new[k] == t for k, t in table.items())
        table = new


def congruent(x, y, equations):
    """Ground congruence on the queried values and both sides of every equation."""
    parent = {}

    def collect(t):
        if t not in parent:
            parent[t] = t
            if isinstance(t, tuple):
                for child in t:
                    collect(child)

    def find(t):
        while parent[t] != t:
            t = parent[t]
        return t

    def merge(u, v):
        a, b = find(u), find(v)
        if a == b:
            return False
        parent[a] = b
        return True

    collect(x)
    collect(y)
    for a, b in equations:
        collect(a)
        collect(b)
        merge(a, b)
    while True:
        pairs, changed = {}, False
        for t in parent:
            if isinstance(t, tuple):
                key = find(t[0]), find(t[1])
                changed |= merge(t, pairs.setdefault(key, t))
        if not changed:
            return find(x) == find(y)


def constant_tree(t):
    """An equation may mention only constants and application."""
    return isinstance(t, Constant) or (
        isinstance(t, tuple) and len(t) == 2 and all(map(constant_tree, t)))


class Alphabet:
    def __init__(self, ground=()):
        self.bodies = []
        self.table = {}
        self.templates = []
        self.ground = list(ground)
        if any(not constant_tree(l) or not constant_tree(r) for l, r in self.ground):
            raise ValueError("expected equations between constant trees")
        self.equations = self.ground

    def evaluate(self, t):
        if not isinstance(t, tuple):
            return t
        f, arg = map(self.evaluate, t)
        if not isinstance(f, int):
            return f, arg
        if not isinstance(arg, int):
            return plug(self.templates[f], arg)
        head = self.table[f, arg]
        return InertCall(f, arg) if head is None else head

    def add(self, body):
        # Compare on a fresh inert variable before extending the alphabet.
        v = self.evaluate(body)
        for i, older in enumerate(self.templates):
            if congruent(v, older, self.equations):
                return i
        if isinstance(v, tuple) and v[1] == HOLE and not has_hole(v[0]):
            return read(v[0])
        i = len(self.bodies)
        self.bodies.append(body)
        self.templates.append(v)
        self.table = heads(self.bodies)
        self.equations = self.ground + [
            (InertCall(f, a), self.evaluate(plug(self.bodies[f], a)))
            for (f, a), r in self.table.items() if a is not None and r is None
        ]
        return i

    def name(self, term, inside=False):
        if isinstance(term, Constant):
            return term
        if isinstance(term, int):
            if inside and term == 0:
                return HOLE
            raise ValueError("each abstraction and the input must be closed")
        if len(term) == 1:
            return self.add(self.name(term[0], True))
        l, r = term
        return self.name(l, inside), self.name(r, inside)


def equal_closed(s, t, ground=()):
    alphabet = Alphabet(ground)
    l = alphabet.name(s)
    r = alphabet.name(t)
    return congruent(alphabet.evaluate(l), alphabet.evaluate(r), alphabet.equations)


def equivalent(s, t):
    return equal_closed(specialize(s), specialize(t))
