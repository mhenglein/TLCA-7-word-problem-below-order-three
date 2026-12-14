"""Local checks for direct bounds and the one-phase periodic values."""
from collections import Counter, deque
from functools import cache
from hashlib import sha256
from itertools import product as lists
import json
from pathlib import Path
import sys

from layer import (check, compiled, evaluate, height, j, n, node, pref, product,
                   spine, strip)


def root(t):
    return t.args[0] if t.kind in ("s", "n") else 0


@cache
def max_index(t):
    m = max(map(root, t.args)) if t.kind == "B" else -1
    return max([m] + [max_index(v) for v in t.args if hasattr(v, "kind")])


def estimate(tree, a, v):
    # Sort is a Boolean (stack or nonstack). No layers are built here.
    if tree in ("x", "y"):
        return (a if tree == "x" else v), -1
    (s, i), u = estimate(tree[0], a, v)
    (t, k), w = estimate(tree[1], a, v)
    if s and not i:
        return (t, k + 1), max(u, w)
    return (False, int(s)), max(u, w, max(i - 1, k) if i else -1)


def bounds(slots, stats, expect):
    tree = spine(slots)
    h = height(tree)
    z = node("z")
    for level in (h + 2, h + 6):
        maximum = -1
        for high in (n(level), pref(z, level)):
            for a, v in ((high, n(0)), (n(0), high)):
                pair = lambda x: (x.kind == "n", root(x))
                (s, i), m = estimate(tree, pair(a), pair(v))
                t = evaluate(tree, a, v, product)
                check(not s and not i and t.kind == "J")
                check(max_index(t) == m)
                maximum = max(maximum, m)
                stats["bound_pairs"] += 1
        check(maximum - level <= 0 if expect else maximum == level + 1)
    if len(slots) == 3:
        layer, _, opening, _, _ = compiled(tree, Counter())
        t = opening(layer(n(0), n(0)))
        check(t.kind == "C" and opening(t).kind == "J")
        stats["third_C"] += 1


def periodic(last, stats):
    O, E = node("Omega"), node("E")

    def w(a, v):
        return a if last == "x" else v

    def T(i):
        return node("T", i)

    def S(p, u):
        return node("S", p, u) if p else j(u, u)

    def H(a, v):
        return j(j(v, v), w(a, v))

    @cache
    def K(k):
        t = T(k)
        for i in reversed(range(k - 1)):
            t = H(n(i), t)
        return t

    def D(p, u):
        if not p:
            return u
        t = j(S(p, u), w(pref(u, p - 1), pref(u, p)))
        for i in reversed(range(p - 1)):
            t = H(pref(u, i), t)
        return t

    def M(p, u):
        return j(S(p, u), w(O, pref(u, p)))

    @cache
    def expose(t):
        if t == E:
            return j(j(E, O), node("tag", 0))
        if t.kind == "T":
            k, = t.args
            a = K(k)
            if last == "y":
                return j(a, t)
            if k == 1:
                return j(a, pref(H(n(0), a)))
            return j(a, j(K(k - 1), H(K(k - 1), a)))
        if t.kind == "S":
            p, u = t.args
            return j(u, D(p, u))
        return t

    def left(t):
        t = expose(t)
        check(t.kind == "J")
        return t.args[0]

    def right(t):
        t = expose(t)
        check(t.kind == "J")
        return t.args[1]

    @cache
    def B(a, v):
        if v == O:
            return j(E, w(a, O))
        if v.kind != "n":
            p, u = strip(v)
            return j(S(p, u), w(a, v))
        k, = v.args
        if last == "y":
            return T(k) if k else O
        if k:
            return j(K(k), B(K(k), a))
        if a == n(0):
            return O
        return pref(B(n(0), a))

    def mul(a, v):
        if a == O:
            check(v == O)  # no trimming oracle in these local checks
            return E
        if a.kind == "n":
            for i in reversed(range(root(a))):
                v = B(n(i), v)
            return v if v == O else pref(v)
        p, u = strip(a)
        for i in reversed(range(p)):
            v = B(pref(u, i), v)
        return j(u, v)

    @cache
    def join(s, t):
        if s == t:
            return True
        l, r = expose(s), expose(t)
        if l.kind != r.kind:
            return False
        if l.kind == "s" and root(l) == root(r):
            return join(strip(l)[1], strip(r)[1])
        return l.kind == "J" and all(join(a, b) for a, b in zip(l.args, r.args))

    def conflict(x, y):
        pairs = deque([(x, y, 0)])
        seen = set()
        while pairs and len(seen) < 2000:
            l, r, depth = pairs.popleft()
            if l == r or (l, r) in seen:
                continue
            seen.add((l, r))
            l, r = expose(l), expose(r)
            if l.kind == r.kind == "J":
                for a, v in zip(l.args, r.args):
                    pairs.append((a, v, depth + 1))
            elif l.kind == r.kind == "s" and root(l) == root(r):
                pairs.append((strip(l)[1], strip(r)[1], depth + 1))
            elif l != r:
                return depth
        raise AssertionError("no witnessed difference within the cap")

    for k in range(1, 13):
        t = T(k)
        for i in range(2*k - 1):
            if i:
                check(t != T(k))
            t = left(t)
        check(t == T(k))
        stats["cycles"] += 1
    check(left(left(E)) == E)
    rigid = [E, j(E, O), T(1), T(2), K(3), S(1, T(1)), j(T(1), n(0))]
    terms = [O] + [n(k) for k in range(6)] + [pref(r, p) for r in rigid for p in range(5)]
    check(mul(n(1), n(0)) == O)
    for a in terms:
        for v in terms:
            check(join(B(a, v), mul(mul(v, v), w(a, v))))
            stats["layer_" + last] += 1
    for r in rigid:
        for q in range(9):
            check(left(left(M(q, r))) == r)
            t = D(q, r)
            for i in range(q):
                if last == "x":
                    check(right(t) == pref(r, i))
                t = left(left(t))
            check(t == r)
            stats["trace_" + last] += 1
            for p in range(q):
                d = conflict(M(p, r), M(q, r))
                stats["separated_" + last] += 1
                stats["max_depth_" + last] = max(stats["max_depth_" + last], d)
                if last == "x" and p == 1 and q == 2 and r == T(1):
                    stats["single_loop_depth"] = d
            if q and last == "y":
                conflict(S(q, r), M(0, D(q, r)))
                stats["excluded_trim"] += 1


def main():
    stats = Counter()
    for d in range(3, 9):
        for slots in lists("xy", repeat=d):
            bounds(slots, stats, True)
            stats["leaf_lists"] += 1
    for d in range(1, 9):
        bounds(("y",)*3 + (("x", "y"), ("y", "x"))*d, stats, True)
        stats["mixed_pass"] += 1
    bounds(("y",)*3 + ((("y", ("y", "x")), "y"),), stats, False)
    stats["mixed_fail"] += 1
    for w in "xy":
        periodic(w, stats)
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in ("leaves.py", "layer.py")}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
