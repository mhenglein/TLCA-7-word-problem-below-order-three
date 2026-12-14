"""Check the repeated right projections and the exceptional depth."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from layer import (b, check, evaluate, height, j, n, node, pref, product,
                   specialize, spine)


def read(t, i, s, last):
    check(0 <= i <= s)
    while t.kind == "J":
        if i == 0:
            return t.args[1]
        i -= 1
        t = t.args[0]
    if t.kind == "B":
        return t.args[(last == "y") == (i < s)]
    return None


def chain(t, count, value):
    for _ in range(count):
        t = j(t, value)
    return t


def run(s, last, mode, floor, stats):
    first = "y" if last == "x" else "x"
    z = node("z")
    # A readable path of spurious stack observations inside the parameter.
    param = chain(z, s, n(7))
    phi = specialize(mode, floor, param)
    h = node("h", 2)
    raw = node("R", h)
    vals = [n(0), n(2), z, pref(z, 2), h, raw, chain(raw, s, n(1))]
    starts = [("y", ("x", "x"), ("y", "y")),
              ((("x", "x"), "y"), ("x", "y"))]
    for start in starts:
        tree = spine(start + (first,) + (last,)*s)
        check(floor >= 2*height(tree) + 10)
        for a in vals:
            for v in vals:
                ordinary = evaluate(tree, phi(a), phi(v), product)
                special = evaluate(tree, a, v, lambda u, w: product(u, w, mode))
                check(phi(special) == ordinary)
                for i in range(s+1):
                    expected = a if (first if i == s else last) == "x" else v
                    check(read(b(a, v), i, s, last) == expected)
                    check(read(special, i, s, last) == expected)
                    check(read(ordinary, i, s, last) == phi(expected))
                    stats["slot_" + mode] += 1
                stats["opening_" + mode] += 1
    X = lambda t: read(t, s if last == "y" else 0, s, last)
    Y = lambda t: read(t, s if last == "x" else 0, s, last)
    image = phi(raw)
    d0 = image if mode == "G" else image.args[1]
    for depth in range(1, s+1):
        t = phi(chain(raw, depth, n(1)))
        at_raw = read(t, depth, s, last)
        result = read(t, s, s, last)
        if mode == "U" and depth < s:
            check(at_raw == d0 and result == n(7))
            cur = d0
            for i in range(floor-1):
                early = read(cur, depth, s, last)
                check(at_raw != early)
                if last == "y":
                    check(X(at_raw) == param and X(early) == pref(param, i+1))
                else:
                    check(early == pref(param, i))
                cur = Y(cur)
                stats["early_exclusion"] += 1
            stats["entered_parameter"] += 1
        elif mode == "G" and last == "x":
            check(at_raw == result == n(0))
            stats["constant_zero"] += 1
        else:
            check(at_raw == result)
            for _ in range(floor - (mode == "G")):
                result = Y(result)
            check(result == phi(h))
            stats["recovered_" + mode] += 1
    phi.cache_clear()
    node.cache_clear()


def main():
    stats = Counter()
    for s in range(1, 11):
        for last in "xy":
            for mode in "GU":
                run(s, last, mode, 48, stats)
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in ("repeat.py", "layer.py")}
    print(json.dumps({"counts": stats, "floor": 48, "sha256": hashes,
                      "python": sys.version.split()[0]}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
