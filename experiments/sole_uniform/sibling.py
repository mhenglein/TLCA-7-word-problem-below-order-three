"""Bounded controls for observations on paths to the second target."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

from address import cost, literal, separate
from exits import Body, tie
from first_returns import special
from layer import check
from pair import match, unary, variants


INF = (10**9, 0)
ZERO = (0, 0)


def add(c, l=0, r=0):
    if c == INF:
        return INF
    return c[0]+r, c[1]+l


def stack(k):
    return True, k, INF


def ordinary(k=0, c=INF):
    return False, k, c


def mul(b, x, y, mark=None):
    s, p, u = x
    t, q, v = y
    if s and not p:
        return t, q+1, v
    hit = t and q == 0 and mark == (s, p-1)
    if s and t:
        k = (b.special if p == 1 and not q else
             2 if p == 1 and b.d == 1 else 1)
        return ordinary(k, ZERO if hit else INF)
    if s:
        return ordinary(1, add(v, b.d*p))
    if t:
        return ordinary(0, ZERO if hit else add(u, 1))
    return ordinary(0, min(add(u, 1), add(v, b.d*p, 1)))


def layer(b, x, y, mark=None):
    def go(t):
        if isinstance(t, str):
            return x if t == "x" else y
        return mul(b, go(t[0]), go(t[1]), mark)
    return go(b.a)


@cache
def entry(b):
    return layer(b, ordinary(0, ZERO), ordinary())[2]


def delay(b, u, p, y):
    if not p:
        return y
    z = layer(b, ordinary(p-1, u), y)
    check(not z[0])
    if p == 1:
        return z
    if p == 2:
        return layer(b, ordinary(0, u), z)
    a = entry(b)
    by_operator = INF if a == INF else add(u, a[1], a[0])
    return ordinary(0, min(by_operator, add(z[2], b.d*(p-1))))


def explicit(b, u, p, y):
    for i in reversed(range(p)):
        y = layer(b, ordinary(i, u), y)
    return y


def observe(b, ground, row, level, target, bound, slow=False):
    """Address strings mapped to right shapes and truncated child distances."""
    mark = ground, target
    compute = explicit if slow else delay

    def step(x, y):
        return y[:2], min(bound, x[2]), min(bound, y[2])

    def expose(x, y):
        s, p, u = x
        check(not s)
        return step(x, compute(b, u, p, y))

    def run(s, p, u, y):
        # p layers from a stack or a nonstack operator.
        if slow:
            v = y
            inside = []
            for i in reversed(range(p)):
                z = stack(i) if s else ordinary(i, u)
                inside.append(v)
                v = layer(b, z, v)
        out = []
        for i in range(p):
            z = stack(i) if s else ordinary(i, u)
            v = y if i == p-1 else ordinary(0, add(y[2], b.d*(p-1-i)))
            if slow:
                check(v == inside[p-1-i])
            spine = []
            a = b.a
            while not isinstance(a, str):
                spine.append(a[1])
                a = a[0]
            w, segment = v, []
            for slot in reversed(spine):
                t = evaluate(slot, z, v)
                segment.append(expose(w, t))
                w = mul(b, w, t)
            out.extend(reversed(segment))
        return tuple(out)

    def evaluate(t, x, y):
        if isinstance(t, str):
            return x if t == "x" else y
        return mul(b, evaluate(t[0], x, y), evaluate(t[1], x, y))

    big = stack(level) if ground else ordinary(level)
    x, y = (big, stack(0)) if row else (stack(0), big)

    def build(t):
        if isinstance(t, str):
            return (x if t == "x" else y), {}
        a, l = build(t[0])
        v, r = build(t[1])
        ret = mul(b, a, v, mark)
        if ret[2] == ZERO:
            return ret, {"": ()}
        s, p, u = a
        found = {}
        if l and add(u, 1) == ret[2]:
            found.update({"L"+w: (expose(a, v),)+words for w, words in l.items()})
        if r and add(v[2], b.d*p, int(not s)) == ret[2]:
            head = "" if s else "R"
            extra = () if s else (expose(a, v),)
            lefts = run(s, p, u, v)
            found.update({head+"L"*len(lefts)+w: extra+lefts+words
                          for w, words in r.items()})
        return ret, found


    v, found = build(b.a)
    if row:
        head = "" if ground else "R"
        extra = () if ground else (
            step(ordinary(), ordinary(0, add(v[2], b.d*level))),)
        lefts = run(ground, level, INF, v)
        found = {head+"L"*len(lefts)+w: extra+lefts+words
                 for w, words in found.items()}
    check(found.keys() == literal(b, ground, row, level, target))
    return found


def passes(p, q, shapes=False):
    def aligned(w):
        a = p[w]
        for z, v in q.items():
            if not w.endswith(z):
                continue
            u = a[-len(z):]
            if u == v or (shapes and all(x[0] == y[0] for x, y in zip(u, v))):
                return True
        return False

    if cost(next(iter(p))) < cost(next(iter(q))):
        p, q = q, p
    return not all(aligned(w) for w in p)


def trial(b, table, ground, f, slow=False):
    (a, _), (c, e) = table
    levels = f+c-a, f
    delta = min(cost(w) for i, n in enumerate(levels)
                for w in literal(b, ground, i, n, f+e))
    return [observe(b, ground, i, n, f+e, delta, slow)
            for i, n in enumerate(levels)]


def main():
    stats = Counter()
    for ij, b in variants():
        t = b.tables()[1]
        if tie(t) and match(*unary(b, t, 23)) == "residual":
            p, q = trial(b, t, False, 23)
            check(not passes(p, q, True) and passes(p, q), ij)
            stats["previous_unary"] += 1

    left, right = special(1, 1, 1, 1)
    first = ("y", ("x", "x"), ("y", "x"), (("x", "x"), ("x", "x")),
             ("x", ("y", "x")), ("x", ("x", "x")), ("x", "y"))
    for v, w in product(first, ("x", "y", ("y", "x"))):
        for mid in ((), ("x",), ("y",), (("x", "x"), "y")):
            b = Body((v, w, left)+mid+(right,))
            stats["letters"] += 1
            for i, t in enumerate(b.tables()):
                check(tie(t))
                p, q = trial(b, t, not i, 18)
                check([p, q] == trial(b, t, not i, 18, True))
                if separate(set(p), set(q)):
                    # With these slots the leading spine already contains
                    # (y (y x)) y as a competing maximal second origin.
                    check(v == ("y", "x") and w == "y")
                    stats["direct"] += 1
                    continue
                hit = ("shape" if passes(p, q, True) else "distance" if passes(p, q)
                       else "residual")
                stats[("ground_" if not i else "unary_")+hit] += 1
                if v == "y":
                    check(hit != "residual")
                if v == ("y", "x") and w == "x" and not mid:
                    check(hit == "residual")

            # Include finite operator and operand costs, different counts,
            # and stack inputs. Check the formula against each individual layer.
            for count, y in product((0, 1, 2, 3, 5, 12),
                                    (stack(0), stack(4), ordinary(), ordinary(0, ZERO),
                                     ordinary(4, (0, 8)), ordinary(7, (2, 3)))):
                for u in (INF, ZERO, (1, 3)):
                    check(delay(b, u, count, y) == explicit(b, u, count, y))
                    stats["delay_comparisons"] += 1
            entry.cache_clear()
    files = ("sibling.py", "pair.py", "address.py", "first_returns.py",
             "exits.py", "layer.py", "brief.py")
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
