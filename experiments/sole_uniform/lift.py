"""Small checks of symbolic stacks. Compare literal specialization with eager products."""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys

from both import Both, jumps
from check import require


class Symbolic(Both):
    """Use tuples ('h', c) as high stack indices. Integers remain low."""
    def high(self, c):
        return self.n(("h", c))

    def prefix(self, v):
        tag, *args = self.nodes[v]
        if tag != "n":
            return self.node("s", v)
        a = args[0]
        return self.n(a+1) if type(a) is int else self.high(a[1]+1)

    def layers(self, base, lo, hi, b):
        for k in reversed(range(lo, hi)):
            b = self.A(self.n(k) if base is None else self.prefix_many(k, base), b)
        return b

    def product(self, a, b):
        tag, t, *_ = self.nodes[a]
        kind, u, *_ = self.nodes[b]
        if tag == "n":
            if t == 0:
                return self.prefix(b)
            if type(t) is tuple:
                return self.prefix(self.node("R", t[1], b))
            if kind == "n":
                return self.prefix(self.node("K", t, u))
            z = self.layers(None, 1, t, b)
            return self.prefix(self.node("U", *self.strip(z)))
        p, w = self.strip(a)
        if p and kind == "n":
            if p == 1:
                return self.node("Q", u, w)
            if u == 0:
                return self.node("Z", p-1, w)
        return self.node("J", w, self.layers(w, 0, p, b))

    def open(self, a):
        tag, t, v = self.nodes[a]
        if tag == "K":
            return self.open(self.layers(None, 0, t, self.n(v)))
        if tag == "Q":
            return self.node("J", v, self.A(v, self.n(t)))
        if tag == "Z":
            return self.node("J", v, self.layers(v, 0, t+1, self.n(0)))
        if tag == "S":
            return self.node("J", v, self.layers(v, 0, t, self.prefix_many(t, v)))
        if tag == "U":
            return self.A(self.n(0), self.prefix_many(t, v))
        if tag == "R" and t:
            return self.node("R", t-1, self.A(self.high(t-1), v))
        require(tag == "J", tag, t)
        return a

    def first_raw(self, t):
        previous = None
        for k in range(2000):
            tag, a, b = self.nodes[t]
            if tag == "K" and type(b) is int:
                return None, previous
            if tag == "R":
                return k, previous
            op, t, previous = self.nodes[self.open(t)]
            require(op == "J")
        raise RuntimeError("UNKNOWN after 2000 steps")


def ground(e, g, N):
    def index(t):
        return t if type(t) is int else N+t[1]

    @cache
    def phi(t):
        tag, k, *args = e.nodes[t]
        if tag == "n":
            return g.n(index(k))
        if tag == "s":
            return g.prefix(phi(k))
        u = args[0]
        if tag == "K":
            return g.node("K", k, index(u))
        if tag == "R":
            # Specialize the argument first, even at high-on-high applications.
            p, r = g.strip(g.product(g.n(N+k), phi(u)))
            require(p == 1)
            return r
        if tag == "J":
            return g.node("J", phi(k), phi(u))
        return g.node(tag, index(k), phi(u))

    return phi


def sample(e):
    k = e.node("K", 1, 0)
    r = e.node("R", 0, e.n(0))
    return [e.n(0), e.n(1), e.n(2), e.high(0), e.high(1), k, e.prefix(k),
            e.prefix_many(2, k), e.prefix(r), e.prefix_many(2, r), e.node("K", 1, ("h", 0)),
            e.node("Q", ("h", 0), r), e.node("Z", 1, r), e.node("U", 1, r), e.node("S", 1, r)]


def specialize(tails, N, counts):
    e, g = Symbolic(tails), Both(tails)
    phi = ground(e, g, N)
    vals = sample(e)
    for a in vals:
        for b in vals:
            require(phi(e.product(a, b)) == g.product(phi(a), phi(b)), tails, N, a, b)
            require(phi(e.A(a, b)) == g.A(phi(a), phi(b)), tails, N, a, b)
            counts["products_and_layers"] += 1
    for u in (e.node("K", 1, 0), e.node("R", 0, e.high(0))):
        roots = [e.node("Q", t, u) for t in (0, 1, ("h", 0))]
        roots += [e.node(tag, p, u) for tag in ("U", "S", "Z") for p in (1, 2)]
        roots += [e.node("K", l, t) for l in (1, 2) for t in (0, 1, ("h", 0), ("h", 1))]
        roots += [e.node("U", 0, u)]
        for a in roots:
            require(phi(e.open(a)) == g.open(phi(a)), tails, N, e.nodes[a])
            counts["literal_openings"] += 1
    for b in vals:
        a = e.node("R", 1, b)
        require(g.open(phi(a)) == g.open(phi(e.open(a))))
        counts["raw_decrements"] += 1
    counts["max_eager"] = max(counts["max_eager"], len(g.nodes))
    counts["max_symbolic"] = max(counts["max_symbolic"], len(e.nodes))
    phi.cache_clear()
    e.clear()
    g.clear()


def reading(tails, counts, extra=False):
    e = Symbolic(tails)
    vals = sample(e)
    d = e.d
    if extra:
        vals += [e.high(19), e.prefix_many(21, e.node("R", 0, e.high(14)))]
    for c in ((1, 2, 11) if extra else (1, 2)):
        for b in vals:
            r = e.node("R", c, b)
            t = r
            for _ in range(c):
                t = e.open(t)
            require(e.nodes[t][:2] == ("R", 0))
            first, before = e.first_raw(e.nodes[t][2])
            tag, index, *_ = e.nodes[b]
            if tag == "n":
                expected = d*c-1 if type(index) is tuple else d*(c+index)-2
                require(first == expected and first % d != 0, e.nodes[b], first)
                counts["zero_against_high_stack"] += 1
            else:
                require(first is None or (first >= d*c and e.nodes[before][0] != "n"))
                counts["zero_against_high_nonstack"] += 1
            # Test the special right child A*(r,v), with a bare raw input.
            for v in vals:
                z = e.walk(e.A(r, v), "L"*(d-1))
                tag, k, *_ = e.nodes[v]
                if tag == "n" and not k:
                    require(z == r)
                    counts["L_zero"] += 1
                elif tag == "n" and type(k) is tuple:
                    require(z == e.node("R", k[1], r))
                    for _ in range(k[1]):
                        z = e.open(z)
                    first, before = e.first_raw(e.nodes[z][2])
                    require(first == d*k[1] and (not first or before == e.high(k[1]-1)))
                    counts["L_high"] += 1
                elif tag == "n":
                    first, before = e.first_raw(z)
                    require(first == d*k and before == e.n(k-1))
                    counts["L_positive"] += 1
                else:
                    p, w = e.strip(v)
                    op, left, right = e.nodes[z]
                    require(op == "J" and left == w)
                    first, before = e.first_raw(z)
                    require(first is None or (first and e.nodes[before][0] != "n"))
                    require(e.first_raw(right)[0] == d*p)
                    counts["L_nonstack"] += 1
    counts["max_symbolic"] = max(counts["max_symbolic"], len(e.nodes))
    e.clear()


def letters():
    x, y = "xy"
    ey, ex, fy, fx = jumps(2, 1, 1, 0)
    a = x, y
    yield x, y
    yield y, x
    yield (y, y), (x, x)
    yield (x, x), (y, y)
    yield (x, y), (y, x)
    yield (ex, ey), ((a, (fx, fy)), (a, a))
    yield (x, (y, y)), ((y, x), (y, y)), (x, x)


def main():
    counts = Counter()
    for tails in letters():
        reading(tails, counts, tails == ("x", "y"))
        for n in (2, 3):
            specialize(tails, n, counts)
    src = [Path(__file__).with_name(n) for n in ("lift.py", "both.py", "nested.py",
                                                  "diagonal.py", "local.py", "check.py")]
    return {"python": sys.version.split()[0],
            "sources": {p.name: sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
