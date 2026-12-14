"""Inspect paths to every maximal jump. Retain only left children in D and U."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

from layer import check, evaluate, height, j, n, node, pref, strip
from brief import comb, shape, short


def core(s):
    v = "y"
    for _ in range(s):
        v = "x", v
    return (("x", "x"), v)


@cache
def sample(k):
    if k == 0:
        return tuple((core(s), (s,)) for s in (1, 2, 4))
    out = [((l, f), jumps) for l in "xy" for f, jumps in sample(k-1)]
    for i in range(k):
        for (f, l), (g, r) in product(sample(i), sample(k-i-1)):
            out.append(((f, g), l+r))
    return tuple(out)


def run(v, jumps, counts):
    a = "y", v
    h = height(a)
    H = 2*h+11
    kind, special = short((v,))
    check(kind == "one" and not comb(v))
    counts["letters"] += 1
    counts["larger_side"] += int(max(jumps) > jumps[0])
    lost = node("other")

    # A nonempty D on a nonstack has p literal left choices to its
    # stripped input. The discarded right subtrees are not inspected.
    def delay(p, v):
        if not p:
            return v
        r = strip(v)[1]
        for _ in range(p):
            r = j(r, lost)
        return r

    def mul(x, y):
        (s, p), (t, q) = shape(x), shape(y)
        if s and not p:
            return pref(y)
        if s and t:
            k = 1 if p > 1 else 2 if q else special
            return pref(node("K", p, q), k)
        if s:
            return pref(node("U", p-1, *strip(y)))
        u = strip(x)[1]
        if not p:
            return j(u, y)
        if t:
            return node("C", p, q, u)
        return j(u, delay(p, y))

    def view(x, y):
        return evaluate(a, x, y, mul, lambda b: node("S", *strip(b)))

    def inspect(root, high, unary):
        # All possible locations in this restricted tree. U contributes
        # one more left choice than its first subscript.
        found = []
        todo = [(root, 0)]
        while todo:
            t, d = todo.pop()
            if t.kind == "J":
                todo.extend((c, d+1) for c in t.args)
            if t.kind == "s":
                todo.append((t.args[1], d+1))
            if t.kind == "K":
                i, k = t.args
                if i == 1 and k > high:
                    check(not unary)
                    found.append((k-high, d))
            if t.kind == "U":
                i, k, r = t.args
                if i == 0 and k > high:
                    check(unary)
                    found.append((k-high, d))
                else:
                    todo.append((r, d+i+1))
        check(sorted(x for x, _ in found) == sorted(jumps))
        for x, d in found:
            if x == max(jumps):
                check(d > 0)
                counts["maximal_occurrences"] += 1
                counts["max_path"] = max(counts["max_path"], d)

    z = node("z")
    for high in (H, H+5):
        inspect(strip(view(n(0), n(high)))[1], high, False)
        inspect(view(n(0), pref(z, high)), high, True)
        counts["matching_rises"] += 1
    for i, k in product(range(1, 4), range(4)):
        t = mul(n(i-1), view(n(i-1), n(k)))
        check(shape(t) == shape(mul(n(i), n(k))))
        counts["stack_equations"] += 1
    node.cache_clear()


def main():
    counts = Counter()
    for k in range(4):
        for v, jumps in sample(k):
            run(v, jumps, counts)
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in ("jumps.py", "brief.py", "layer.py")}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": counts}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
