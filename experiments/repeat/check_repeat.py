"""Finite checks of A019. Oracle steps use de Bruijn substitution, not the table."""
from collections import Counter
from itertools import product
import json

from compare_repeat import K, Tower, Constant, equivalent, value
from check_binders import abstractions, steps


def spine(f, arg, n):
    for _ in range(n):
        f = (f, arg)
    return f


def m_term(p):
    return (spine(0, 0, p - 1),)


def w_term(m):
    return ((spine(1, 0, m),),)


def expand(t):
    if isinstance(t, Tower):
        raw = w_term(t.m) if t.m else ((1,),)
        for _ in range(t.height):
            raw = (raw,)
        return raw
    if isinstance(t, Constant):
        if isinstance(t.name, Tower):
            return expand(t.name)
        _, d = t.name
        return (w_term(d.m), expand(d)), expand(d)
    if isinstance(t, tuple):
        return tuple(map(expand, t))
    return t


def check_cores(m, k, counts):
    r = m - k
    h = r - 2
    towers = [w_term(m)]
    for _ in range(k):
        towers.append((towers[-1],))
    d = towers[-1]
    a = [spine(t, d, j + 2) for j, t in enumerate(towers)]
    b = [((spine(t, 0, j + r),), d) for j, t in enumerate(towers)]
    q = (spine((spine(1, 0, m),), 0, r - 1),), d
    p = m_term(m + r - 1), d

    def test(term, *expected):
        for n in [0, h, 2*h]:
            observed = Counter(steps(spine(term, d, n)))
            predicted = Counter(("beta", spine(u, d, n)) for u in expected)
            assert observed == predicted, (m, k, n, term, observed, predicted)
            counts["core_cases"] += 1
            counts["core_steps"] += observed.total()

    for j in range(k + 1):
        test(a[j], a[j-1] if j else b[k])
        test(b[j], spine(a[j], d, h), b[j-1] if j else q)
    test(q, spine(b[k], d, h), p)
    test(p, spine(a[k], d, 2*h))
    tower = Tower(m, k)
    call = (Tower(m), tower), tower
    for x, y in product(range(7), repeat=2):
        same = x == y if h == 0 else (x - y) % h == 0
        assert equivalent(spine(call, tower, x), spine(call, tower, y)) == same
        counts["residue_pairs"] += 1


def normalize(t):
    """Try just the first contraction each time. A cutoff is inconclusive."""
    for _ in range(60):
        stack = [t]
        for _ in range(1600):
            if not stack:
                break
            v = stack.pop()
            if isinstance(v, tuple):
                stack.extend(v)
        if stack:
            return None
        step = next(steps(t), None)
        if step is None:
            return t
        t = step[1]
    return None


def check_products(counts):
    ts = [Tower(m, k) for m in [0, 2, 3, 4] for k in range(4)]
    gs = [t for n in range(2, 8) for t in abstractions(n)]
    samples = {}
    for d, g in product(ts, gs + ts):
        for t in [(d, g), (g, d), ((d, g), d), ((g, d), d)]:
            expected = normalize(expand(t))
            result = value(t)
            actual = normalize(expand(result))
            if expected is None or actual is None:
                assert expected is None and actual is None, ("investigate asymmetric cutoff", t)
                counts["inconclusive_products"] += 1
                continue
            assert expected == actual, (t, expected, result, actual)
            counts["normal_products"] += 1
            representative = samples.setdefault(expected, t)
            assert equivalent(t, representative), (t, representative)
    # Compare representatives of distinct normal forms, including every tower.
    pairs = list(samples.items())
    assert all(expand(d) in samples for d in ts)
    counts["distinct_normals"] = len(pairs)
    for (u, x), (v, y) in product(pairs, repeat=2):
        assert equivalent(x, y) == (u == v), (u, v, x, y)
        counts["normal_pairs"] += 1


def controls():
    i, m = m_term(1), m_term(2)
    omega = m, m
    w = Tower(2)
    assert equivalent((w, K), i)
    assert equivalent((w, Tower(4)), m_term(5))
    assert equivalent((Tower(4), Tower(4, 3)), Tower(4))
    assert equivalent(((w, omega), K), ((omega, K), K))
    assert not equivalent((omega, K), (omega, w))
    assert not equivalent(omega, (omega, K))
    assert not equivalent((omega, w), w)
    # Build eta-equivalent terms through a closed first argument.
    eta = ((omega, 0),)
    assert equivalent((eta, w), (omega, w))
    assert equivalent((K, (omega, w)), (K, (eta, w)))
    assert not equivalent((K, (omega, w)), (K, (eta, K)))
    # X(D) at positive period, compared under a binder and in an inert context.
    d = Tower(4)
    x = (d, d), d
    assert equivalent((K, x), (K, spine(x, d, 2)))
    assert not equivalent((K, x), (K, (x, d)))
    assert equivalent((omega, x), (omega, spine(x, d, 2)))
    assert not equivalent((omega, x), (omega, (x, d)))
    # A singular h=0 symbol must be distinct from every other such symbol.
    assert not equivalent(((w, w), w), ((Tower(3), Tower(3, 1)), Tower(3, 1)))
    for bad in [0, ((1,),), (K,), (Constant(K), i), ((0, 1),)]:
        try:
            value(bad)
        except ValueError:
            continue
        raise AssertionError(("invalid input", bad))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable Python assertions")
    counts = Counter()
    for m in range(2, 11):
        for k in range(m-1):
            check_cores(m, k, counts)
    controls()
    check_products(counts)
    print(json.dumps(dict(status="PASS", summary="Finite checks only", **counts),
                     sort_keys=True))
