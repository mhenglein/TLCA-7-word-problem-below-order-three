"""Two-slot observations on whole layers. No equivalence search."""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


# Nodes share identical children. Equality below is literal DAG equality.
class Node:
    def __init__(self, kind, args):
        self.kind, self.args = kind, args


@cache
def node(kind, *args):
    return Node(kind, args)


def n(i):
    return node("n", i)


def b(x, y):
    return node("B", x, y)


def j(u, v):
    return node("J", u, v)


def pref(v, k=1):
    if k == 0:
        return v
    if v.kind in ("n", "h"):
        return node(v.kind, v.args[0] + k)
    p, u = strip(v)
    return node("s", p + k, u)


def strip(v):
    return v.args if v.kind == "s" else (0, v)


def rigid(v):
    return v.kind not in ("n", "h", "s")


@cache
def level(v):
    return max([v.args[0] if v.kind in ("s", "n") else 0] +
               [level(a) for a in v.args if isinstance(a, Node)])


@cache
def pure_level(v):
    sub = [pure_level(a) for a in v.args if isinstance(a, Node)]
    pure = v.kind not in ("R", "h") and all(a for a, _ in sub)
    return pure, level(v) if pure else max([0] + [m for _, m in sub])


def delay(u, p, v, layer=b):
    for i in reversed(range(p)):
        v = layer(n(i) if u is None else pref(u, i), v)
    return v


def product(a, v, mode=None):
    if a.kind == "h":
        check(mode in ("G", "U"))
        for i in reversed(range(a.args[0])):
            v = b(node("h", i), v)
        r = node("R", v)
        return pref(r) if mode == "G" else r
    if a.kind == "n":
        return pref(delay(None, a.args[0], v))
    p, u = strip(a)
    return j(u, delay(u, p, v))


def evaluate(tree, a, v, mul, square=None):
    if tree in ("x", "y"):
        return a if tree == "x" else v
    l, r = tree
    x = evaluate(l, a, v, mul, square)
    if square and l in ("x", "y") and l == r and x.kind == "s":
        return square(x)
    return mul(x, evaluate(r, a, v, mul, square))


def specialize(mode, floor, param):
    @cache
    def phi(v):
        if v.kind == "h":
            m = floor + v.args[0]
            return n(m) if mode == "G" else pref(param, m)
        if v.kind == "R":
            end = phi(v.args[0])
            if mode == "G":
                return delay(None, floor, end)
            return j(param, delay(param, floor, end))
        return node(v.kind, *(phi(a) if isinstance(a, Node) else a for a in v.args))
    return phi


def project(v, name, last):
    if v.kind == "B":
        return v.args[name == "y"]
    check(v.kind == "J")
    return v.args[1] if name == last else project(v.args[0], last, last)


def stack_trace(v, mode, last, floor, param, end):
    if mode == "U":
        v = project(v, last, last)
    for i in range(floor):
        x = n(i) if mode == "G" else pref(param, i)
        check(project(v, "x", last) == x)
        v = project(v, "y", last)
    check(v == end)


def compiled(tree, stats):
    @cache
    def layer(a, v):
        if a.kind != "n":
            return body(a, v)
        if v.kind == "n":
            return node("K", a.args[0], v.args[0])
        p, u = strip(v)
        return node("U", a.args[0], p, u)

    @cache
    def mul(a, v):
        if a.kind == "n":
            return pref(delay(None, a.args[0], v, layer))
        p, u = strip(a)
        if p and v.kind == "n":
            return node("C", p, v.args[0], u)
        return j(u, delay(u, p, v, layer))

    @cache
    def body(a, v):
        return evaluate(tree, a, v, mul, lambda x: node("S", *strip(x)))

    def opening(t):
        stats["open_" + t.kind] += 1
        if t.kind == "K":
            i, k = t.args
            return body(n(i), n(k))
        if t.kind == "U":
            i, p, u = t.args
            return body(n(i), pref(u, p))
        if t.kind == "C":
            p, k, u = t.args
            return j(u, delay(u, p, n(k), layer))
        check(t.kind == "S")
        p, u = t.args
        return j(u, delay(u, p, pref(u, p), layer))

    @cache
    def translate(t):
        terms = [translate(a) if isinstance(a, Node) else a for a in t.args]
        return layer(*terms) if t.kind == "B" else node(t.kind, *terms)

    def check_mul(x, y):
        t = mul(translate(x), translate(y))
        check(translate(product(x, y)) == (opening(t) if t.kind == "C" else t))
        stats["product_translation"] += 1
        return product(x, y)

    def check_square(x):
        e = node("S", *strip(translate(x)))
        check(translate(product(x, x)) == opening(e))
        return product(x, x)

    return layer, body, opening, check_mul, check_square


def replace_on_right(t, old, new):
    if t == old:
        return new
    check(t.kind in ("J", "B", "s"))
    l, r = t.args
    return node(t.kind, l, replace_on_right(r, old, new))


def height(tree):
    return 0 if tree in ("x", "y") else 1 + max(map(height, tree))


def spine(slots):
    t = "y"
    for v in slots:
        t = t, v
    return t


def run(slots, stats, floor):
    tree = spine(slots)
    last = slots[-1]
    d = len(slots)
    h = height(tree)
    check(floor >= 2*h + 10)
    z = node("z")
    small = [n(0), n(1), n(2), z, pref(z), pref(z, 2)]
    layer, body, opening, check_mul, check_square = compiled(tree, stats)
    for a in small:
        for v in small:
            out = evaluate(tree, a, v, product)
            direct = product(a, out)
            saturated = product(pref(a), v)
            check(replace_on_right(saturated, b(a, v), out) == direct)
            check(out == evaluate(tree, a, v, check_mul, check_square))
            first = layer(a, v)
            root = opening(first) if first.kind in ("K", "U") else first
            check(root == body(a, v) and root.kind == "J")
            if first.kind == "U":
                t = root
                for _ in slots:
                    if t.kind in ("C", "S"):
                        t = opening(t)
                    check(t.kind == "J")
                    t = t.args[0]
                check(t == strip(v)[1])
                stats["U_path"] += 1
            stats["contraction"] += 1

    high = node("h", 1)
    raw = node("R", high)
    symbolic = small + [high, node("h", 0), raw, j(raw, z),
                        pref(raw, floor + 2), b(z, high)]
    param = b(n(1), j(z, pref(z, floor + 4)))
    for mode in "GU":
        phi = specialize(mode, floor, param)

        def mult(a, v):
            return product(a, v, mode)

        for a in symbolic:
            r = node("R", a)
            stack_trace(phi(r), mode, last, floor, param, phi(a))
            observed = project(phi(j(r, z)), slots[-2], last)
            check(observed == (n(0) if (mode, last) == ("G", "x")
                               else phi(r).args[1]))
            stats["list_trace_" + mode] += 1
            for v in symbolic:
                out = evaluate(tree, a, v, mult)
                check(out.kind == "J" and out.args[0].kind == "J")
                check(project(out, "x", last) == a)
                check(project(out, "y", last) == v)
                check(phi(mult(a, v)) == product(phi(a), phi(v)))
                check(phi(out) == evaluate(tree, phi(a), phi(v), product))
                check(level(out) <= max(level(a), level(v)) + h)
                if n(0) not in (a, v):
                    check(level(out) <= max(level(a), level(v), 1))
                if a not in small or v not in small:
                    pure, bound = pure_level(out)
                    check(not pure and bound <= h + 2)
                    stats["nonpure_" + mode] += 1
                stats["opening_" + mode] += 1
        phi.cache_clear()
    stats["length_" + str(d)] += 1
    stats["last_" + last] += 1
    stats["peak_nodes"] = max(stats["peak_nodes"], node.cache_info().currsize)
    level.cache_clear()
    pure_level.cache_clear()
    node.cache_clear()


def main():
    x, y = "x", "y"
    xx, yy = (x, x), (y, y)
    early = [(y, x, x), (y, yy, xx), (xx, yy, (x, y)),
             ((y, (x, y)), (xx, yy), ((y, x), y)),
             ((xx, (x, y)), ((x, y), x), (yy, (y, (y, x))), ((y, (y, x)), y)),
             (((x, y), x), yy), ((yy, xx), (x, y))]
    stats = Counter()
    floor = 32
    for end in [(x, y), (y, x)]:
        for start in early:
            run(start + end, stats, floor)
        # The same two-projection formula genuinely fails at d=4 and V1=y.
        bad = evaluate(spine((y, x) + end), n(0), n(0), product)
        check(project(bad, end[0], end[1]) != n(0))
        stats["failed_shorter_projection"] += 1
        node.cache_clear()
    print(json.dumps({"python": sys.version.split()[0],
                      "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
                      "floor": floor, "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
