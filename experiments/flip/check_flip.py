"""Finite checks of A010. Beta steps use the independent de Bruijn oracle."""
from collections import Counter
from itertools import product
import json

from compare_flip import (F, H, I, INERT, K, L, app, apply, const, entry, equivalent,
                          evaluate, expansion, first, old, repeat, reverse,
                          same_value, shift, square, traverse, unary)
from check_lark import (body, occurs, power, reducts, shape, shapes,
                        square as duplicate)


def translate(t):
    match t:
        case ("U", a):
            return (body(a, 0),)
        case ("K",):
            return ((1,),)
        case ("D", a):
            return ((body(a, 1),),)
        case ("C", s):
            return (translate(s),)
        case ("F", m):
            return (((0, repeat(duplicate, m, 1)),),)
        case ("L", m):
            return (((repeat(duplicate, m, 1), (0, 0)),),)
        case ("V", m, s):
            return ((repeat(duplicate, m, 0), translate(s)),)
        case ("T", n, s):
            return ((translate(s), repeat(duplicate, n, 0)),)
        case ("app", l, r):
            return translate(l), translate(r)
    raise ValueError(t)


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
            if l == 0:
                return ("F", power(r, 1))
            assert r == (0, 0)
            return ("L", power(l, 1))
        if not occurs(b[0], 0):
            return ("T", power(b[1], 0), decode(b[0]))
        if not occurs(b[1], 0):
            return ("V", power(b[0], 0), decode(b[1]))
    return unary(shape(b, 0))


def stacks(b):
    for depth in range(4):
        for word in product((-1, 0, 1), repeat=depth):
            t = b
            for letter in word:
                t = const(t) if letter == -1 else reverse(letter, t)
            yield t


def check():
    if not __debug__:
        raise RuntimeError("assertions required")
    stats = Counter()
    kinds = Counter()

    def verify(t):
        src = translate(t)
        assert translate(decode(src)) == src
        stats["terms"] += 1
        for reduct in reducts(src):
            other = decode(reduct)
            assert translate(other) == reduct
            assert equivalent(t, other), (t, other)
            stats["steps"] += 1

    for n in range(2, 7):
        for a in shapes(n):
            for b in (unary(a), first(a)):
                for t in stacks(b):
                    result = entry(t)
                    assert same_value(result, traverse(b, t))
                    core, _ = old.split(result)
                    kinds[core[0]] += 1
                    if core[0] == "X":
                        expansion(core)
                    verify(app(b, t))
                    stats["lookups"] += 1

    atoms = [f(a) for n in range(1, 4) for a in shapes(n)
             for f in (unary, first, lambda s: const(unary(s)))]
    live = [("L", m) for m in range(3)] + [("F", m) for m in range(4)]
    for x, y, z in product(atoms + live, repeat=3):
        if "F" in (x[0], y[0], z[0]):
            verify(app(x, app(y, z)))
            verify(app(app(x, y), z))

    normals = atoms + live + [reverse(k, b) for b in (I, K, L, F) for k in range(3)]
    for x, y in product(normals, repeat=2):
        assert not list(reducts(translate(x)))
        assert equivalent(x, y) == (translate(x) == translate(y))
        stats["normal_pairs"] += 1

    x = "x"
    b = unary(((x, x), x))
    w = reverse(0, const(b))
    assert equivalent(app(w, w), b)
    assert not equivalent(app(b, w), const(app(b, w)))
    d = first((x, x))
    assert equivalent(app(d, d), const(app(d, d)))
    f1 = ("F", 1)
    h = app(f1, f1)
    assert evaluate(h) == H
    assert equivalent(h, reverse(0, h))
    assert not equivalent(h, const(h))
    assert evaluate(app(h, h))[0] in INERT
    # Balanced self-application, pending argument reversal and H in both positions.
    corpus = normals + [h, w, app(b, w), app(d, d)] + [app(t, t) for t in live]
    for t in corpus:
        v = evaluate(t)
        assert same_value(square(v), apply(v, v))
        for k in range(3):
            rev = reverse(k, t)
            for word in (app(rev, rev), ("T", k+1, rev), app(h, rev), app(rev, h)):
                verify(word)
            assert same_value(apply(shift(k+1, v), H),
                              apply(v, repeat(square, k+1, H)))
            stats["pending"] += 1
    return dict(stats, lookup_cores=dict(kinds))


if __name__ == "__main__":
    print(json.dumps(dict(status="PASS", summary="Finite checks only", **check()),
                     sort_keys=True))
