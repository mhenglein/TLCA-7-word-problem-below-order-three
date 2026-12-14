"""Periodic prefixes at d=1. Raw templates vs actual recursive applications.

Only finite comparisons attempted. Exhaustion of a bound raises an error.
"""
from collections import Counter
from functools import cache
import hashlib
from itertools import product as choices
import json
from pathlib import Path
import sys
from check import Values, require


class Periodic(Values):
    def __init__(self, chain, alpha, w, counts):
        self.m = len(chain)
        self.N = self.m+2
        self.chain = chain
        self.alpha, self.w = alpha, w
        self.v = ((alpha, "y" if alpha == "x" else "x"), w)
        for l in reversed(chain):
            self.v = (l, self.v)
        super().__init__(None, (self.v,))
        self.counts = counts
        self.active = set()
        self.ops = ("A", "open", "product", "marked", "rank", "W", "C", "U", "eq", "T")
        for name in self.ops[3:]:
            setattr(self, name, cache(getattr(self, name)))

    def release(self):
        self.counts["largest_DAG"] = max(self.counts["largest_DAG"], len(self.nodes))
        for name in self.ops:
            getattr(self, name).cache_clear()
        self.by_node.clear()
        self.nodes.clear()

    def phase(self, i):
        return i % self.N

    def o(self, i):
        return self.node("o", self.phase(i))

    def prefix(self, u):
        row = self.nodes[u]
        return self.o(row[1]+1) if row[0] == "o" else super().prefix(u)

    def wrap(self, r, k):
        for _ in range(k):
            r = self.prefix(r)
        return r

    def strip(self, a):
        k = 0
        while self.nodes[a][0] == "s":
            k, a = k+1, self.nodes[a][1]
        return k, a

    def A(self, x, y):
        return self.product(y, self.eval(self.v, x, y))

    def ends_at_stream(self, i, j):
        seen = set()
        while (i, j) not in seen:
            if (i, j) == (1, 0):
                return True
            seen.add((i, j))
            if len(seen) > 5000:
                raise AssertionError(("trajectory cap", self.v, i, j))
            p, q = (i-1, j) if self.alpha == "x" else (j, i-1)
            i, j = (p, q) if p else (q+1, i-1 if self.w == "x" else j)
        return False

    def product(self, x, y):
        u, v = self.nodes[x], self.nodes[y]
        if u[0] == "o":
            i = u[1]
            if v[0] == "o":
                return self.node("E", i, v[1])
            if v[0] == "n":
                if self.alpha == "x" or (self.w == "y" and v[1] == 0):
                    return self.node("G", i, v[1])
                p = self.o(i-1)
                return self.product(p, self.A(p, y))
            k, r = self.strip(y)
            return self.H(i, k, r)
        if u[0] == v[0] == "n" and u[1]:
            a, b = u[1], v[1]
            if (a, b) == (1, 0):
                return self.o(0)
            if self.ends_at_stream(a, b):
                p = self.n(a-1)
                return self.product(p, self.A(p, y))
            return self.wrap(self.node("K", a, b), 2 if a == 1 else 1)
        return super().product(x, y)

    def raw(self, x, y):
        # Only the ground E and G definitions call this operation.
        tx, ty = self.nodes[x], self.nodes[y]
        if tx[0] != "o":
            return self.product(x, y)
        if ty[0] in ("o", "n"):
            return self.node("E" if ty[0] == "o" else "G", tx[1], ty[1])
        k, r = self.strip(y)
        return self.node("B", tx[1], k, r) if k else self.node("L", tx[1], r)

    def raw_eval(self, t, x, y):
        if isinstance(t, str):
            return x if t == "x" else y
        return self.raw(*(self.raw_eval(child, x, y) for child in t))

    def open(self, t):
        row = self.nodes[t]
        if row[0] in ("L", "B", "o", "n", "s"):
            return t
        if row[0] in ("E", "G"):
            sym, j, h = row
            x = self.o(j-1)
            y = self.o(h) if sym == "E" else self.n(h)
            return self.raw(x, self.raw(y, self.raw_eval(self.v, x, y)))
        if row[0] == "K" and row[1] == 1:
            b = self.eval(self.v, self.n(0), self.n(row[2]))
            for j in reversed(range(row[2])):
                b = self.A(self.n(j), b)
            return b
        return super().open(t)

    def marked(self, s):
        tag, *params = self.nodes[s]
        if tag in ("o", "E", "G", "L", "B"):
            return True
        if tag in ("K", "n"):
            return False
        return any(self.marked(x) for x in (params if tag == "J" else params[-1:]))

    def rank(self, s):
        if not self.marked(s):
            return 0
        row = self.nodes[self.open(s)]
        require(row[0] in ("L", "B", "J"), row)
        return 1+self.rank(row[1]) if row[0] == "J" else 0

    def eq(self, a, b, depth=0):
        # A true comparison strictly decreases minimum common reduct size
        # down these required branches. A repeated pair contradicts that.
        if a == b:
            return True
        pair = (a, b)
        if pair in self.active:
            self.counts["repeated_pairs"] += 1
            return False
        require(depth < 80, "comparison depth", self.v)
        self.active.add(pair)
        try:
            return self.compare(a, b, depth)
        finally:
            self.active.remove(pair)

    def compare(self, a, b, depth):
        u, v = self.nodes[a], self.nodes[b]
        if u[0] in ("Q", "Z") and u[:2] == v[:2]:
            return self.eq(u[2], v[2], depth+1)
        l, r = self.nodes[self.open(a)], self.nodes[self.open(b)]
        if l[0] != r[0] or l[0] in ("n", "o"):
            return False
        if l[0] == "J":
            return self.eq(l[1], r[1], depth+1) and self.eq(l[2], r[2], depth+1)
        require(l[0] in ("B", "L", "s"), l, r)
        return l[:-1] == r[:-1] and self.eq(l[-1], r[-1], depth+1)

    def H(self, i, k, r):
        return self.W(i, r) if not k else self.node("B", i, k, r)

    def T(self, r, k, q):
        for j in reversed(range(k)):
            q = self.A(self.wrap(r, j), q)
        return q

    def C(self, i, k, r, bar=False):
        def symbol(l):
            return ("y" if l == "x" else "x") if bar else l

        z = self.o(i) if symbol(self.w) == "x" else self.wrap(r, k)
        if symbol(self.alpha) == "x":
            head = self.H(i, k, r)
        else:
            d = self.o(i)
            if k:
                q = self.node("L", i, self.C(i, k-1, r, True))
                d = self.T(r, k-1, q)
            head = self.node("J", r, d)
        q = self.node("J", head, z)
        for l in reversed(self.chain):
            q = (self.node("L", i, q) if symbol(l) == "x"
                 else self.node("J", r, self.T(r, k, q)))
        return q

    def U(self, i, k, r):
        return self.T(r, k, self.C(i, k, r))

    def W(self, i, s):
        if self.marked(s):
            row = self.nodes[self.open(s)]
            if row[0] == "J":
                _, r, u = row
                if self.marked(u) and self.nodes[u][0] not in ("o", "s"):
                    if self.chain:
                        base = 0 if self.chain[0] == "x" else 1+self.rank(r)
                    else:
                        base = 1 if self.alpha == "x" else 2+self.rank(r)
                    k = self.rank(u)-base
                    if k >= 0 and self.eq(u, self.U(i, k, r)):
                        self.counts["trims"] += 1
                        return self.H(self.phase(i+1), k, r)
        return self.node("L", i, s)


def exercise(e, counts):
    counts["letters"] += 1
    p = e.n(0)
    t = e.product(e.product(p, p), p)
    require(e.wrap(t, e.N) == t and not e.eq(e.prefix(t), t))
    counts["period_pairs"] += 1
    stream = [e.o(i) for i in range(e.N)]
    stacks = [p, e.n(1), e.n(2)]
    for x, y in choices(stacks+stream, repeat=2):
        a = e.product(e.prefix(x), y)
        b = e.eval(("x", ("y", e.v)), x, y)
        require(e.eq(a, b), "root", e.v, e.nodes[x], e.nodes[y])
        counts["stack_stream_contractions"] += 1
    bases = [e.product(t, t), e.product(t, p),
             e.node("J", e.product(t, t), t), e.node("J", e.product(t, p), p)]
    for i in range(e.N):
        for b in stream+stacks:
            u = e.product(e.o(i), b)
            if e.nodes[u][0] in ("E", "G"):
                v = e.open(u)
                require(e.nodes[v][0] in ("L", "B"), e.v, e.nodes[v])
                counts["ground_exposures"] += 1
        for r in bases:
            for k in range(3):
                z = e.wrap(r, k)
                c = e.C(i, k, r)
                actual = e.eval(e.v, e.o(i), z)
                require(e.eq(c, actual), "C", e.v, i, k)
                if e.alpha == "y":
                    actual_bar = e.eval(e.v, z, e.o(i))
                    require(e.eq(e.C(i, k, r, True), actual_bar), "bar", e.v, i, k)
                    require(e.eq(e.product(e.o(i), actual_bar), e.node("L", i, actual_bar)),
                            "outer bar", e.v, i, k)
                    counts["swapped_chains"] += 1
                u = e.U(i, k, r)
                require(e.rank(u) == k+e.rank(e.C(i, 0, r)), "rank", e.v, i, k)
                expected = e.product(e.o(i+1), z)
                expanded = e.product(e.o(i), e.A(e.o(i), z))
                require(e.eq(expected, expanded), "stream equation", e.v, i, k)
                counts["ordinary_stream_contractions"] += 1
                if k == 0:
                    m = e.phase(i-1)
                    v = e.node("J", r, u)
                    w = e.node("J", v, e.U(m, 0, v))
                    require(e.eq(e.W(m, w), expected), "repeat", e.v, m)
                    counts["two_returns"] += 1
    e.release()


def main():
    counts = Counter()
    for m in range(4):
        for chain in choices("xy", repeat=m):
            for alpha, w in choices("xy", repeat=2):
                exercise(Periodic(chain, alpha, w, counts), counts)
    sources = (Path(__file__).with_name(n) for n in ("periodic.py", "check.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
