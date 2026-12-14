"""Test the competing counts and the competing stack sorts with one earlier slot."""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys

from layer import (b, check, evaluate, height, j, n, node, pref, product,
                   rigid, specialize, spine, strip)
from prefixed import witness
from repeat import read


def trees(k):
    if k == 1:
        yield from "xy"
    for i in range(1, k):
        for l in trees(i):
            for r in trees(k - i):
                yield l, r


def comb(t):
    while t not in ("x", "y"):
        l, t = t
        if l not in ("x", "y"):
            return False
    return True


def run(V, s, last, counts):
    A = spine((V, "x" if last == "y" else "y") + (last,)*s)
    z = node("z")
    values = [n(0), n(1), n(3), z, pref(z, 3), b(z, n(0)),
              node("h", 1), node("R", n(2))]

    @cache
    def expose(t):
        return t if t.kind != "B" else evaluate(A, *t.args, product)

    for mode in "GU":
        phi = specialize(mode, 16, b(n(1), j(z, n(1))))

        def mul(u, v):
            return product(u, v, mode)

        def exclude(t, v, description):
            path = witness(phi(t), phi(v), expose)
            counts["excluded_" + description] += 1
            key = "max_" + description
            counts[key] = max(counts[key], len(path))

        def slot(t):
            return read(t, 0, s, last)

        for a in values:
            for c in values:
                out = evaluate(A, a, c, mul)
                check(phi(out) == expose(b(phi(a), phi(c))))
                check(slot(out) == (c if last == "y" else a))
                for i in range(s):
                    check(read(out, i, s, last) == slot(out))
                val = evaluate(V, a, c, mul)
                check(rigid(strip(val)[1]))
                q, t = strip(mul(c, val))
                check(q <= height(V) + 1)
                counts["openings_" + mode] += 1
                e = read(out, s, s, last)
                if last == "y":
                    for i in range(q):
                        if c == n(0) and rigid(e):
                            # On the shorter side x must be this actual class.
                            alt, u = strip(mul(n(0), evaluate(V, e, n(0), mul)))
                            if alt == i:
                                exclude(t, u, "different_count")
                        e = slot(e)
                    check(e == a)
                    counts["q_" + str(q)] += 1
                elif q == 0:
                    check(e == c)
                else:
                    # At a nonstack opponent E forces that same operand.
                    check(rigid(e))
                    exclude(t, mul(e, evaluate(V, a, e, mul)),
                            "zero" if c == n(0) else "positive")
                    if c != n(0):
                        # Open several successive E results and find b again.
                        for _ in range(4):
                            check(e.kind == "B" and e.args[1] == c)
                            e = read(evaluate(A, *e.args, mul), s, s, last)
                        check(e.kind == "B" and e.args[1] == c)
                        counts["stack_walks"] += 1
        phi.cache_clear()
    expose.cache_clear()
    node.cache_clear()


def main():
    counts = Counter()
    cases = [v for k in (3, 4) for v in trees(k) if not comb(v)]
    x, y = "x", "y"
    for u in (x, (y, x), (x, y), (y, (x, y))):
        w = ((x, y), y)
        v = u, w
        cases.extend(((y, (y, v)), (x, (x, (y, v)))))
    for v in cases:
        check(not comb(v))
        for s in (1, 2, 3):
            for last in "xy":
                run(v, s, last, counts)
                counts["letters"] += 1
    files = ("leading.py", "layer.py", "prefixed.py", "repeat.py")
    digests = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
               for p in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": digests,
                      "counts": counts, "floor": 16}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
