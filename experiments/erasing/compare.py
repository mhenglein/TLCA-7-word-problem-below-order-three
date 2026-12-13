"""Tree comparator for A006. Input shapes use 'x' and ordered Python pairs.

Input terms are unary(shape), first(shape), const(unary(shape)), and app(f,t).
Only these constructors plus const(t) for a closed t are source syntax.
"""
from functools import cache


def unary(shape):
    return ("U", shape)


def first(shape):
    return ("D", shape) if shape != "x" else ("K",)


def app(f, t):
    return ("app", f, t)


def const(t):
    return t if t[0] == "W" else ("C", t)


def tower(t, depth):
    for _ in range(depth):
        t = const(t)
    return t


def split(t):
    i = 0
    while t[0] == "C":
        i += 1
        t = t[1]
    return t, i


def fold(shape, t, combine):
    if shape == "x":
        return t
    l, r = shape
    return combine(fold(l, t, combine), fold(r, t, combine))


def spine(a):
    args = []
    while a != "x":
        a, r = a
        args.append(r)
    return args[::-1]


def comb(a):
    while a != "x":
        x, a = a
        if x != "x":
            return False
    return True


@cache
def levels(shape, n):
    """Kleene iteration on the finite flat domains. None is unknown."""
    table = [None] * (n + 1)

    def combine(l, r):
        if l is None:
            return None
        if l > 0:
            return l - 1
        return None if r is None else table[r]

    for _ in range(n + 2):
        new = [fold(shape, j, combine) for j in range(n + 1)]
        if new == table:
            return tuple(new)
        assert all(k is None or k == new[j] for j, k in enumerate(table))
        table = new
    raise AssertionError("fixed point bound")


@cache
def entry(head, i):
    kind, shape = head
    if kind == "U":
        k = levels(shape, i)[i]
        return ("X", head, i) if k is None else tower(head, k)
    assert kind == "D"
    args = spine(shape)
    j = len(args) - 1
    if i > j:
        return tower(head, i - j)
    if i == j and (args[-1] == "x" or (j == 0 and comb(args[-1]))):
        return ("W", head)
    return tower(("Z", head, i), 1 + int(i == j))


def apply(f, t):
    """At an active atom, only a different base or a simpler case recurses."""
    tag = f[0]
    if tag == "K":
        return const(t)
    if tag == "C":
        return f[1]
    if tag == "W":
        return f
    if tag in ("U", "D"):
        base, i = split(t)
        if base == f:
            return entry(f, i)
        value = fold(f[1], t, apply)
        return value if tag == "U" else const(value)
    assert tag in ("X", "Z", "pair")
    return ("pair", f, t)


def evaluate(t):
    match t:
        case ("C", s):
            return const(evaluate(s))
        case ("app", l, r):
            return apply(evaluate(l), evaluate(r))
        case ("U", _) | ("D", _) | ("K",):
            return t
    raise ValueError("outside the erasing grammar")


@cache
def equation(symbol):
    tag, head, i = symbol
    rhs = fold(head[1], tower(head, i), apply)
    if tag == "Z" and i == len(spine(head[1])) - 1:
        assert rhs[0] == "C"
        rhs = rhs[1]
    assert rhs[0] in ("X", "Z", "pair"), (symbol, rhs)
    return rhs


def children(t):
    return t[1:] if t[0] in ("pair", "C") else ()


def equivalent(t, u):
    """Congruence closure of reachable equations, using atomic shape labels."""
    s, r = evaluate(t), evaluate(u)
    if s == r:
        return True
    todo = [s, r]
    parent = {}
    equations = []
    while todo:
        x = todo.pop()
        if x in parent:
            continue
        parent[x] = x
        todo.extend(children(x))
        if x[0] in ("X", "Z"):
            y = equation(x)
            equations.append((x, y))
            todo.append(y)

    def find(x):
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        a, b = find(x), find(y)
        if a == b:
            return False
        parent[b] = a
        return True

    for x, y in equations:
        union(x, y)
    changed = True
    while changed:
        changed = False
        seen = {}
        for x in parent:
            if children(x):
                key = (x[0], *(find(c) for c in children(x)))
                changed |= union(x, seen.setdefault(key, x))
    return find(s) == find(r)
