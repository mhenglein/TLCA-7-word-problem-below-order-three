"""Independent beta-step oracle. Indices are de Bruijn, lambdas are singletons."""
from functools import cache
from itertools import product
import json

from compare import (app, const, entry, equation, equivalent, evaluate,
                     first, levels, split, tower, unary)


@cache
def shapes(n):
    if n == 1:
        return ("x",)
    return tuple((l, r) for k in range(1, n)
                 for l in shapes(k) for r in shapes(n - k))


def body(a, index):
    return index if a == "x" else (body(a[0], index), body(a[1], index))


def translate(t):
    match t:
        case ("U", a):
            return (body(a, 0),)
        case ("D", a):
            return ((body(a, 1),),)
        case ("K",):
            return ((1,),)
        case ("C", u):
            return (translate(u),)
        case ("app", u, v):
            return (translate(u), translate(v))
    raise ValueError(t)


def occurs(t, k):
    if isinstance(t, int):
        return t == k
    return any(occurs(u, k + (len(t) == 1)) for u in t)


def shape(t, i):
    if isinstance(t, int):
        assert t == i
        return "x"
    l, r = t
    return shape(l, i), shape(r, i)


def decode(t):
    if len(t) == 2:
        return app(decode(t[0]), decode(t[1]))
    b, = t
    if not occurs(b, 0):
        return const(decode(b))
    if isinstance(b, tuple) and len(b) == 1:
        return first(shape(b[0], 1))
    return unary(shape(b, 0))


def substitute(t, value, depth=0):
    # Only closed arguments occur at redexes of this grammar.
    if isinstance(t, int):
        if t == depth:
            return value
        return t - int(t > depth)
    return tuple(substitute(u, value, depth + (len(t) == 1)) for u in t)


def reducts(t):
    if isinstance(t, int):
        return
    if len(t) == 1:
        b, = t
        if isinstance(b, tuple) and len(b) == 2 and b[1] == 0:
            assert occurs(b[0], 0), ("unexpected eta", t)
        for u in reducts(b):
            yield (u,)
    else:
        l, r = t
        if isinstance(l, tuple) and len(l) == 1:
            assert not occurs(r, 0) and not occurs(r, 1)
            yield substitute(l[0], r)
        for u in reducts(l):
            yield u, r
        for u in reducts(r):
            yield l, u


def check():
    if not __debug__:
        raise RuntimeError("The independent checks require Python assertions")
    family = [a for i in range(1, 7) for a in shapes(i)]
    counts = dict(shapes=len(family), entries=0, equations=0, terms=0,
                  steps=0, normal_pairs=0)
    for a in family:
        large = levels(a, 6)
        for j in range(7):
            assert levels(a, j) == large[:j+1]
            for op in [first(a), unary(a)]:
                if op[0] == "K":
                    continue
                v = entry(op, j)
                base, depth = split(v)
                if base[0] in ("X", "Z"):
                    equation(base)
                    counts["equations"] += 1
                counts["entries"] += 1

    def verify(t):
        src = translate(t)
        assert translate(decode(src)) == src
        counts["terms"] += 1
        for u in reducts(src):
            other = decode(u)
            assert translate(other) == u and equivalent(t, other), (t, other)
            counts["steps"] += 1

    for a in family:
        for op in [first(a), unary(a)]:
            for depth in range(7):
                verify(app(op, tower(op, depth)))

    small = [a for i in range(1, 4) for a in shapes(i)]
    atoms = [f(a) for a in small for f in (unary, first, lambda s: const(unary(s)))]
    for l, m, r in product(atoms, repeat=3):
        verify(app(l, app(m, r)))
        verify(app(app(l, m), r))

    normals = [tower(a, i) for a in atoms for i in range(3)]
    for t, u in product(normals, repeat=2):
        assert not list(reducts(translate(t)))
        assert equivalent(t, u) == (translate(t) == translate(u))
        counts["normal_pairs"] += 1

    x = "x"
    d = first((x, x))
    e = first((x, (x, x)))
    loop = app(d, d)
    assert equivalent(loop, const(loop))
    assert not equivalent(loop, app(e, e))
    assert evaluate(app(first((x, (x, (x, x)))), first((x, (x, (x, x))))))[0] == "W"
    p = unary(((x, x), x))
    pp = app(p, p)
    assert evaluate(pp) != evaluate(app(pp, p))
    assert equivalent(pp, app(pp, p))
    assert equivalent(const(pp), const(app(pp, p)))
    assert not equivalent(pp, app(pp, const(p)))
    return counts


if __name__ == "__main__":
    print(json.dumps({"status": "PASS", "summary": "Finite checks only", **check()},
                     sort_keys=True))
