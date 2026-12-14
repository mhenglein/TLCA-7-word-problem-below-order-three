"""High nonstack formulas against the eager product and exposure implementation."""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys

from both import Both
from check import require
from lift import Symbolic, letters


class Unary(Symbolic):
    """The high nonstack is a distinct value. No integer N in these calculations."""
    def high(self, c):
        return self.node("h", c)

    def prefix(self, v):
        tag, t, *_ = self.nodes[v]
        return self.high(t+1) if tag == "h" else super().prefix(v)

    def product(self, a, b):
        tag, t, *_ = self.nodes[a]
        kind, u, *_ = self.nodes[b]
        if tag == "h":
            return self.node("R", t, b)
        if (tag, t, kind) == ("n", 1, "h"):
            return self.prefix(self.node("W", u))
        return super().product(a, b)

    def A(self, x, y):
        tag, p, *_ = self.nodes[y]
        if tag != "h":
            return super().A(x, y)

        def visit(tree):
            if tree == "x":
                return x
            if tree == "y":
                return y
            if tree == ("y", "y"):
                return self.node("T", p)
            return self.product(visit(tree[0]), visit(tree[1]))

        return visit(self.body)

    def open(self, a):
        tag, c, *_ = self.nodes[a]
        if tag == "W":
            return self.A(self.n(0), self.high(c))
        if tag == "T":
            return self.node("R", c, self.high(c))
        return super().open(a)


def substitute(e, g, n, r):
    @cache
    def phi(t):
        tag, k, *args = e.nodes[t]
        if tag == "n":
            return g.n(k)
        if tag == "s":
            return g.prefix(phi(k))
        if tag == "h":
            return g.prefix_many(n+k, r)
        if tag in ("T", "W"):
            return g.node("S" if tag == "T" else "U", n+k, r)
        u = args[0]
        if tag == "R":
            return g.product(g.prefix_many(n+k, r), phi(u))
        if tag == "J":
            return g.node("J", phi(k), phi(u))
        return g.node(tag, k, u if tag == "K" else phi(u))
    return phi


def check_specialization(tails, n, counts):
    e, g = Unary(tails), Both(tails)
    # The actual parameter includes ordinary unary labels above n.
    r = g.node("J", g.node("S", n+2, g.node("K", 1, 1)), g.n(1))
    phi = substitute(e, g, n, r)
    u = e.node("R", 0, e.high(1))
    k = e.node("K", 1, 1)
    vals = [e.n(i) for i in range(3)] + [e.high(i) for i in range(2)]
    vals += [k, e.prefix(k), e.prefix_many(2, k), u, e.prefix(u), e.prefix_many(2, u),
             e.node("J", u, e.high(0)), e.node("T", 0), e.node("W", 1)]
    for a in vals:
        for b in vals:
            require(phi(e.product(a, b)) == g.product(phi(a), phi(b)), tails, n, a, b)
            require(phi(e.A(a, b)) == g.A(phi(a), phi(b)), tails, n, a, b)
            counts["product_and_layer_pairs"] += 1
        for c in (1, 2):
            raw = e.node("R", c, a)
            require(g.open(phi(raw)) == g.open(phi(e.open(raw))))
            counts["raw_decrements"] += 1
    roots = [e.node("W", i) for i in (0, 1)]
    for v in (k, u, e.node("W", 0), e.node("T", 1)):
        roots += [e.node(tag, p, v) for tag in ("U", "S", "Z", "Q") for p in (1, 2)]
        roots += [e.node(tag, 0, v) for tag in ("U", "Q")]
    for a in roots:
        require(phi(e.open(a)) == g.open(phi(a)), tails, n, a)
        counts["literal_openings"] += 1
    for j in (0, 1):
        square = e.node("T", j)
        require(g.open(phi(square)) == phi(e.open(square)))
        counts["raw_squares"] += 1
    counts["max_specialization"] = max(counts["max_specialization"], len(g.nodes))
    phi.cache_clear()
    e.clear()
    g.clear()


def check_paths(tails, n, counts):
    g = Both(tails)
    d = g.d
    r = g.node("K", 2, 1)
    x = g.prefix_many(n, r)
    a = g.prefix_many(n-1, r)
    vals = [g.n(t) for t in range(4)] + [g.prefix_many(p, r) for p in (0, 1, 2, n+1)]
    for b in vals:
        root = g.product(x, b)
        right = g.walk(root, "R")
        require(g.walk(root, "L") == r)
        for k in range(n-1):
            need = g.prefix_many(k, r)
            require(g.walk(right, "L"*(d*(k+1)-1)+"R") == need)
            counts["intermediate_tests"] += 1
        before = g.walk(right, "L"*(d*n-2))
        at = g.walk(before, "L")
        if b == g.n(0):
            require(at == r)
            # V2 on (a, n0) uses ordinary application, including at y y.
            require(before == g.product(x, g.eval(tails[0], a, b)))
            counts["zero"] += 1
        elif g.nodes[b][0] == "n":
            t = g.nodes[b][1]
            require((1, at) == g.strip(g.product(b, a)))
            u = g.walk(at, "L")
            require(g.walk(u, "L"*(d*t-2)) == g.product(a, g.n(t-1)))
            require(g.walk(u, "L"*(d*t-1)) == r)
            counts["positive"] += 1
        else:
            p, v = g.strip(b)
            require(at == g.product(b, a))
            op, arg, child = g.nodes[at]
            require((op, arg) == ("J", v))
            if p:
                require(g.walk(child, "L"*(d*p-1)) == g.product(a, g.prefix_many(p-1, v)))
                require(g.walk(child, "L"*(d*p)) == r)
            else:
                require(child == a)
            counts["nonstack"] += 1
    counts["max_paths"] = max(counts["max_paths"], len(g.nodes))
    g.clear()


def main():
    counts = Counter()
    for tails in letters():
        for n in (2, 3):
            check_specialization(tails, n, counts)
            check_paths(tails, n, counts)
    check_paths(("x", "y"), 6, counts)
    src = [Path(__file__).with_name(n) for n in
           ("unary_lift.py", "lift.py", "both.py", "nested.py", "diagonal.py",
            "local.py", "check.py")]
    return {"python": sys.version.split()[0],
            "sources": {p.name: sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
