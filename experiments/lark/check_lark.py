"""Independent beta contraction, with variable lifting for redexes under T."""
import json
from itertools import product

from compare_lark import (L, R, ROOT, app, const, diagonal, equivalent, evaluate,
                          first, repeat, same_value, unary)
from check import body, occurs, shape, shapes


def square(t):
    return t, t


def translate(t):
    match t:
        case ("U", a):
            return (body(a, 0),)
        case ("D", a):
            return ((body(a, 1),),)
        case ("K",):
            return ((1,),)
        case ("C", v):
            return (translate(v),)
        case ("L", m):
            return (((repeat(square, m, 1), (0, 0)),),)
        case ("T", n, v):
            return ((translate(v), repeat(square, n, 0)),)
        case ("app", v, w):
            return translate(v), translate(w)
    raise ValueError(t)


def power(t, index):
    depth = 0
    while t != index:
        a, b = t
        assert a == b
        t = a
        depth += 1
    return depth


def decode(t):
    if len(t) == 2:
        return app(decode(t[0]), decode(t[1]))
    b, = t
    if not occurs(b, 0):
        return const(decode(b))
    if isinstance(b, tuple):
        if len(b) == 1:
            if not occurs(b[0], 0):
                return first(shape(b[0], 1))
            l, r = b[0]
            assert r == (0, 0)
            return ("L", power(l, 1))
        if not occurs(b[0], 0):
            return ("T", power(b[1], 0), decode(b[0]))
    return unary(shape(b, 0))


def lift(t, amount, depth=0):
    if isinstance(t, int):
        return t + (amount if t >= depth else 0)
    return tuple(lift(x, amount, depth + (len(t) == 1)) for x in t)


def substitute(t, value, depth=0):
    if isinstance(t, int):
        if t == depth:
            return lift(value, depth)
        return t - int(t > depth)
    return tuple(substitute(u, value, depth + (len(t) == 1)) for u in t)


def reducts(t):
    if isinstance(t, int):
        return
    if len(t) == 1:
        b, = t
        if isinstance(b, tuple) and len(b) == 2 and b[1] == 0:
            assert occurs(b[0], 0), ("unexpected eta", t)
        for r in reducts(b):
            yield (r,)
    else:
        l, r = t
        if isinstance(l, tuple) and len(l) == 1:
            yield substitute(l[0], r)
        for u in reducts(l):
            yield u, r
        for u in reducts(r):
            yield l, u


def check():
    if not __debug__:
        raise RuntimeError("assertions required")
    stats = dict(terms=0, steps=0, normal_pairs=0)
    def verify(t):
        src = translate(t)
        assert translate(decode(src)) == src
        stats["terms"] += 1
        for r in reducts(src):
            term = decode(r)
            assert translate(term) == r and equivalent(t, term), (t, term)
            stats["steps"] += 1

    atoms = [f(a) for n in range(1, 4) for a in shapes(n)
             for f in (unary, first, lambda s: const(unary(s)))]
    live = [("L", m) for m in range(5)]
    normals = atoms + live + [const(x) for x in live]
    for x, y in product(normals, repeat=2):
        assert not list(reducts(translate(x)))
        assert equivalent(x, y) == (translate(x) == translate(y))
        stats["normal_pairs"] += 1
    for x, y, z in product(atoms + live, repeat=3):
        if any(t in live for t in (x, y, z)):
            verify(app(x, app(y, z)))
            verify(app(app(x, y), z))

    m = unary(("x", "x"))
    mm = app(m, m)
    w = first(("x", "x"))
    loop = app(w, w)
    j = app(L, mm)
    rec = app(app(L, L), app(L, L))
    assert evaluate(rec) == R
    assert evaluate(app(app(L, L), L)) == ("L", 2)
    assert equivalent(app(L, loop), const(loop))
    assert not equivalent(app(L, mm), const(mm))
    assert not equivalent(app(rec, first("x")), app(rec, unary("x")))
    assert not equivalent(app(rec, mm), app(rec, j))
    assert same_value(ROOT, ("O", repeat(diagonal, 4, ROOT)))
    # Only the endpoints have O labels. The join must traverse intermediate squares.
    inert = evaluate(mm)
    assert same_value(("O", inert), ("O", repeat(diagonal, 4, inert)))
    assert not same_value(("O", inert), ("O", ("pair", inert, R)))
    for n in range(2, 6):
        q = ("q", n)
        assert same_value(q, ("pair", repeat(diagonal, n-2, q), q))
        assert not same_value(q, ("q", n+1))
    for t in normals + [mm, loop, j, rec] + [app(x, x) for x in live]:
        for n in range(1, 5):
            shifted = ("T", n, t)
            verify(shifted)
            verify(("T", n, shifted))
            verify(app(shifted, shifted))
            verify(app(rec, shifted))
            assert equivalent(app(rec, shifted), app(rec, app(shifted, shifted)))
    for n in range(1, 6):
        a = ("T", n, mm)
        assert equivalent(app(a, a), app(mm, repeat(lambda u: app(u, u), n, a)))
    return stats


if __name__ == "__main__":
    print(json.dumps({"status": "PASS", "summary": "Finite checks only", **check()},
                     sort_keys=True))
