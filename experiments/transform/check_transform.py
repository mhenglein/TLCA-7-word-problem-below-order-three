"""Independent de Bruijn contractions and finite negative controls for A020."""
from collections import Counter
from functools import cache
from itertools import product
import json

from compare_transform import Call, Constant, Head, K, Tower, binary, equivalent, value
from compare_binders import equal_closed
from check_binders import abstractions, steps
import compare_repeat as older


def spine(t, u, r):
    assert r >= 0
    for _ in range(r):
        t = t, u
    return t


def sq(n, t):
    if n == 0:
        return t
    v = sq(n - 1, t)
    return v, v


def raw(t):
    if isinstance(t, Tower):
        if t.base is None:
            base = ((1,),)
        else:
            n, m = t.base.n, t.base.m
            base = ((spine((1, sq(n, 0)), 0, m),),)
        for _ in range(t.height):
            base = (base,)
        return base
    if isinstance(t, Constant):
        if isinstance(t.name, Tower):
            return raw(t.name)
        call = t.name
        assert isinstance(call, Call)
        d = raw(call.tower)
        b = raw(Tower(call.tower.base))
        return (b, d if call.kind == "X" else b), d
    if isinstance(t, tuple):
        return tuple(map(raw, t))
    return t


def expect(t, betas, counts, others=()):
    """Exact multiset, including redexes below lambdas and repeated targets."""
    predicted = Counter(("beta", u) for u in betas)
    predicted.update(others)
    actual = Counter(steps(t))
    assert actual == predicted, (t, actual - predicted, predicted - actual)
    counts["core_cases"] += 1
    for (kind, _), n in actual.items():
        counts["core_" + kind] += n


def y_table(n, m, counts):
    b = raw(binary(n, m))
    d = raw(Tower(Head(n, m), n))
    v = sq(n, d)
    z = {d}
    for i in range(n):
        z = {raw(Tower(Head(n, m), n-i-1)), *product(z, repeat=2)}
    h = m - 1
    a = lambda t, u: ((t, u), d)
    l = lambda t: ((spine((t, sq(n, 0)), 0, m),), d)
    inner = (spine((sq(n, 1), sq(n, 0)), 0, m),)
    j = (spine(inner, 0, m),), d
    r = (spine((sq(n, 0), sq(n, 0)), 0, 2*m - 1),), d
    for t, u in product(z, repeat=2):
        inside = [(kind, a(t1, u)) for kind, t1 in steps(t)]
        inside += [(kind, a(t, u1)) for kind, u1 in steps(u)]
        expect(a(t, u), [l(u)] if t == b else [], counts, inside)
    for t in z:
        targets = [spine(a(t, v), d, h)] + ([j] if t == b else [])
        expect(l(t), targets, counts, [(kind, l(q)) for kind, q in steps(t)])
    expect(j, [spine(l(v), d, h), r], counts)
    expect(r, [spine(a(v, v), d, 2*h)], counts)


def x_table(n, m, k, counts):
    d = raw(Tower(Head(n, m), k))
    v = sq(n, d)
    h = m-k-1
    s = h+2
    ts = [raw(Tower(Head(n, m), l)) for l in range(k)]
    a = [spine(t, d, i+2) for i, t in enumerate(ts)]
    e = lambda u: spine((d, u), d, k+1)
    l = (spine((d, sq(n, 0)), 0, m),), d
    f = [((spine(t, 0, i+s),), d) for i, t in enumerate(ts)]
    inner = (spine((1, sq(n, 0)), 0, m),)
    j = (spine(inner, 0, s-1),), d
    r = (spine((0, sq(n, 0)), 0, 2*m-k-1),), d
    for i in range(k):
        expect(a[i], [a[i-1] if i else l], counts)
        expect(f[i], [spine(a[i], d, h), f[i-1] if i else j], counts)
    eta = (((0,), 0),)
    for u in [v, a[0], j, eta]:
        expect(e(u), [a[k-1]], counts, [(rule, e(u1)) for rule, u1 in steps(u)])
    expect(l, [spine(e(v), d, h), f[-1]], counts)
    expect(j, [spine(l, d, h), r], counts)
    expect(r, [spine(e(v), d, 2*h)], counts)


def periodic_calls(n, m, counts):
    b = binary(n, m)
    calls = []
    for k in [None, *range(1, m)]:
        d = Tower(b.base, n if k is None else k)
        t = (b, b if k is None else d), d
        h = m-1 if k is None else m-k-1
        for i, j in product(range(6), repeat=2):
            match = i == j if h == 0 else (i-j) % h == 0
            assert equivalent(spine(t, d, i), spine(t, d, j)) == match
            counts["period_pairs"] += 1
        calls.append((t, d))
    for i, (t, d) in enumerate(calls):
        for u, e in calls[:i]:
            for a, b_count in product(range(3), repeat=2):
                assert not equivalent(spine(t, d, a), spine(u, e, b_count))
                counts["distinct_call_pairs"] += 1


def controls():
    a, b, c, d = map(Constant, "abcd")
    rules = [(c, a), (c, b)]
    assert equal_closed((a,), (b,), rules)
    assert equal_closed((a, a), (c, b), rules)
    assert equal_closed(((a, 0),), b, rules)
    assert equal_closed((((0, a),), ((0, b),)), (((0, c),), ((0, a),)), rules)
    assert not equal_closed(a, d, rules)
    periods = [(a, (a, d)), (b, (b, d))]
    assert equal_closed((a,), ((a, d),), periods)
    assert not equal_closed(((a, 0),), ((b, 0),), periods)
    assert equal_closed(((a, 0),), (a, d), periods)
    assert equal_closed((((0, 0),), a), ((a, d), a), periods)
    assert equal_closed((a, d), a, [(a, (a, d))])
    for bad in [(0, a), ((a,), a), (a, (a, 0))]:
        try:
            equal_closed(a, b, [bad])
        except ValueError:
            continue
        raise AssertionError("non-ground equation accepted")
    for bad in [((1,),), ((0, 1),), Constant(0), (K,)]:
        try:
            value(bad)
        except ValueError:
            continue
        raise AssertionError("out-of-scope input accepted")

    w, f = binary(0, 1), binary(1, 1)
    i = (0,)
    assert equivalent((w, K), i)
    assert equivalent((f, K), ((0, 0),))
    assert equivalent(((w, ((0, i),)), K), i)
    # The eight-step cycle of issue 54 on the uncontracted D = K B.
    p = ((((0, 0), (0, 0)), 0),)
    op = raw(f)
    d0 = raw((K, f))
    u = d0, d0
    bb = op, op
    mid = next(steps(bb))[1]
    last = next(steps(mid))[1]
    seq = [(p, d0), ((u, u), d0), ((((op,), d0), u), d0),
           ((op, u), d0), ((op, ((op,), d0)), d0), (bb, d0),
           (mid, d0), (last, d0), (p, d0)]
    assert all(("beta", y) in set(steps(x)) for x, y in zip(seq, seq[1:]))
    x = (p, (K, f))
    assert equivalent(x, ((f, f), (K, f)))
    assert not equivalent(x, (x, (K, f)))
    assert equivalent((p, Tower(f.base, 2)), Tower(f.base, 1))
    # A persistent call under a binder, in operator position and as an argument.
    g = binary(1, 2)
    d = Tower(g.base, 1)
    first, second = ((g, d), d), ((g, g), d)
    assert not equivalent(first, second)
    assert not equivalent(first, (first, d))
    assert equivalent(second, (second, d))
    assert not equivalent((K, first), (K, second))
    assert equivalent((K, second), (K, (second, d)))
    assert equivalent((second, f), ((second, d), f))
    assert equivalent((x, second), (x, (second, d)))
    assert not equivalent((x, first), (x, second))


@cache
def shapes(n):
    if n == 1:
        return (0,)
    return tuple((u, v) for k in range(1, n)
                 for u, v in product(shapes(k), shapes(n-k)))


def plant(a, t):
    if a == 0:
        return t
    return plant(a[0], t), plant(a[1], t)


def paths(t, inspections=60):
    """Bound the number of terms and inspect at most 1,600 nodes per term."""
    seen = set()
    for _ in range(inspections):
        todo = [t]
        for _ in range(1600):
            if not todo:
                break
            a = todo.pop()
            if isinstance(a, tuple):
                todo.extend(a)
        if todo or t in seen:
            break
        seen.add(t)
        step = next(steps(t), None)
        if step is None:
            return t, seen
        t = step[1]
    return None, seen


def small_terms(counts):
    ts = [Tower(b, k) for b in [None, *(Head(n, m) for n in range(3)
                                         for m in range(1, 4))] for k in range(4)]
    gs = [t for size in range(2, 8) for t in abstractions(size)]
    samples = {raw(d): d for d in ts}

    def probe(t):
        v = value(t)
        left, lp = paths(raw(t))
        right, rp = paths(raw(v))
        if (left is None) != (right is None) and not lp & rp:
            counts["extended_checks"] += 1
            left, lp = paths(raw(t), 180)
            right, rp = paths(raw(v), 180)
            assert left is not None and right is not None, ("inspect cutoff", t)
            counts["extended_steps"] += len(lp) + len(rp) - 2
        if left is None or right is None:
            if lp & rp:
                counts["join_without_normal"] += 1
            else:
                counts["inconclusive"] += 1
            return
        assert left == right, (t, v, left, right)
        counts["normal_products"] += 1
        assert equivalent(t, samples.setdefault(left, t))

    for d, g in product(ts, gs + ts):
        for t in [(d, g), (g, d), ((d, g), d), ((g, d), d)]:
            probe(t)
    for d in ts:
        for size in range(1, 7):
            for a in shapes(size):
                t = (a,), d
                assert equivalent(t, plant(a, d))
                counts["tree_checks"] += 1
                probe(t)
    counts["normal_forms"] = len(samples)
    # Every listed tower and the first 40 further normal forms.
    pairs = list(samples.items())[:80]
    for (s, a), (t, b) in product(pairs, repeat=2):
        assert equivalent(a, b) == (s == t), (a, b, s, t)
        counts["normal_pairs"] += 1


def mixed_calls(counts):
    i, q = (0,), ((0, 0),)
    omega = q, q
    f = binary(1, 1)
    d = Tower(f.base, 1)
    data = [K, i, q, omega, binary(0, 2), f, d, ((f, f), d), ((0, i),)]
    for n, m, x, y in product(range(3), range(1, 4), data, data):
        t = (binary(n, m), x), y
        rhs = spine((x, sq(n, y)), y, m)
        assert equivalent(t, rhs), (n, m, x, y)
        counts["mixed_rules"] += 1


def old_form(t):
    if isinstance(t, Tower):
        if t.base is None:
            return older.Tower(0, t.height)
        assert t.base.n == 0
        return older.Tower(t.base.m + 1, t.height)
    if isinstance(t, tuple):
        return tuple(map(old_form, t))
    return t


def previous_comparison(counts):
    terms = []
    for m in range(1, 5):
        b = binary(0, m)
        for k in range(3):
            d = Tower(b.base, k)
            x = (b, d), d
            terms.extend([d, (b, d), x, (x, d), (K, x), (K, (x, d))])
    for a, b in product(terms, repeat=2):
        assert equivalent(a, b) == older.equivalent(old_form(a), old_form(b))
        counts["previous_pairs"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    counts = Counter()
    controls()
    for n, m in product(range(4), range(1, 6)):
        y_table(n, m, counts)
        for k in range(1, m):
            x_table(n, m, k, counts)
        periodic_calls(n, m, counts)
    small_terms(counts)
    mixed_calls(counts)
    previous_comparison(counts)
    print(json.dumps(dict(status="PASS", summary="Finite checks only", **counts),
                     sort_keys=True))
