"""Finite refutation attempts for the positive-pair cut. Standard library only.

Run from the repository root using Python 3.12. An exceeded limit raises an error, never an inequality verdict.
"""
from collections import Counter
from functools import cache, reduce
import json
from pathlib import Path
import hashlib
import sys


def require(test, *case):
    if not test:
        raise AssertionError(case)


@cache
def trees(leaves):
    if leaves == 1:
        return ("x", "y")
    return tuple((u, v) for i in range(1, leaves)
                 for u in trees(i) for v in trees(leaves - i)
                 if not (u == v and isinstance(u, str)))


def h(t):
    return 0 if isinstance(t, str) else 1 + max(map(h, t))


def power(x, n, y):
    for _ in range(n):
        y = x, y
    return y


def join(x, y):
    return x, y


def subtrees(t):
    yield t
    if isinstance(t, tuple):
        for child in t:
            yield from subtrees(child)


def records(tails, i, j):
    """Independent numerical test. Both children are visited even on a star."""
    found = set()

    def visit(t):
        if isinstance(t, str):
            return i if t == "x" else j
        a, b = map(visit, t)
        if a is None or b is None:
            return None
        if not a:
            return b + 1
        found.add((a, b))
        return None

    observations = tuple(visit(t) for t in tails)
    return found, observations


def rises(tails):
    x, _ = records(tails, 0, 1)
    y, _ = records(tails, 1, 0)
    C = max([0]+[p-1 for p, q in x if not q])
    A = max([0]+[max(p-2, q-1) for p, q in x if q])
    D = max([0]+[max(p, q)-2 for p, q in y])
    G = max([-1]+[max(p-3, q-2) for p, q in y if q])
    parts = set(u for t in tails for u in subtrees(t))
    R = max([0]+[u-1 for u in range(2, max(map(h, tails))+1)
                 if (power("y", u, "x"), "y") in parts])
    return C, A, D, G, R


class Values:
    """Interned syntax. Products below do not inspect numeric record sets."""
    def __init__(self, second, tails):
        self.second = second
        self.tails = tails
        self.nodes = []
        self.by_node = {}
        self.product = cache(self.product)
        self.info = cache(self.info)
        self.open = cache(self.open)
        self.A = cache(self.A)

    def node(self, *row):
        if row not in self.by_node:
            require(len(self.nodes) < 400_000, "DAG cap reached", self.tails)
            self.by_node[row] = len(self.nodes)
            self.nodes.append(row)
        return self.by_node[row]

    def n(self, i):
        return self.node("n", i)

    def prefix(self, v):
        row = self.nodes[v]
        return self.n(row[1]+1) if row[0] == "n" else self.node("s", v)

    def product(self, x, y):
        u, v = self.nodes[x], self.nodes[y]
        if u == ("n", 0):
            return self.prefix(y)
        if u[0] not in ("n", "s"):
            return self.node("J", x, y)
        if u[0] == v[0] == "n":
            return self.prefix(self.node("K", u[1], v[1]))
        if u[0] == "s" and v == ("n", 0):
            k, r = 0, u[1]
            while self.nodes[r][0] == "s":
                k, r = k+1, self.nodes[r][1]
            return self.node("Z" if k else "Q", k, r)
        if u[0] == "s" and self.nodes[u[1]][0] != "s" and v[0] == "n":
            return self.node("Q", v[1], u[1])
        a = self.n(u[1]-1) if u[0] == "n" else u[1]
        return self.product(a, self.A(a, y))

    def eval(self, t, x, y):
        if isinstance(t, str):
            return x if t == "x" else y
        return self.product(*(self.eval(child, x, y) for child in t))

    def A(self, x, y):
        w = self.product(y, x)
        w = self.product(w, x if self.second == "x" else y)
        for t in self.tails:
            w = self.product(w, self.eval(t, x, y))
        return w

    def open(self, t):
        row = self.nodes[t]
        if row[0] == "J":
            return t
        sym, i, j = row
        if sym == "K":
            v = self.n(j)
            for m in reversed(range(i)):
                v = self.A(self.n(m), v)
            return self.open(v)  # includes the d=3 exceptional Q at F_1
        if sym == "Q":
            return self.node("J", j, self.A(j, self.n(i)))
        require(sym == "Z", row)
        a = j
        for _ in range(i):
            a = self.prefix(a)
        return self.product(a, self.A(a, self.n(0)))

    def info(self, t):
        """Literal support, b, largest positive Z. No name is opened."""
        tag, *args = self.nodes[t]
        if tag == "K":
            return frozenset({tuple(args)}), max(args), 0
        if tag == "n":
            return frozenset(), args[0], 0
        if tag == "J":
            (s, b, z), (ss, bb, zz) = map(self.info, args)
            return s | ss, max(b, bb), max(z, zz)
        s, b, z = self.info(args[-1])
        return s, max(b, args[0] if tag == "Q" else 0), max(z, args[0] if tag == "Z" else 0)

    def left_group(self, v):
        seq = []
        v = self.open(v)
        while self.nodes[v][0] != "K":
            op, v, b = self.nodes[self.open(v)]
            require(op == "J", op)
            arg = self.nodes[b]
            seq.append(arg[1] if arg[0] == "n" else None)
        return seq, self.nodes[v][1:]

    def check_equal(self, a, b, fuel):
        """Construct actual finite positive proofs only."""
        if a == b:
            return
        require(fuel, "inconclusive", self.tails)
        u, v = self.nodes[a], self.nodes[b]
        if u[0] == v[0] == "s":
            return self.check_equal(u[1], v[1], fuel-1)
        if u[0] in ("Q", "Z") and u[:2] == v[:2]:
            return self.check_equal(u[2], v[2], fuel-1)
        require(u[0] not in ("s", "n") and v[0] not in ("s", "n"), u, v)
        l, r = self.nodes[self.open(a)][1:]
        ll, rr = self.nodes[self.open(b)][1:]
        self.check_equal(l, ll, fuel-1)
        self.check_equal(r, rr, fuel-1)


def block(second, tails, t):
    return [t if u == "x" else None for u in reversed(tails)] + [
        t if second == "x" else None, t]


def group(second, tails, i, j):
    seq = [x for t in range(i-1) for x in block(second, tails, t)]
    _, obs = records(tails, i-1, j)
    seq += list(reversed(obs if j else obs[1:])) + [None]
    return seq, ((j, i-1) if j else (i, i-1 if second == "x" else 0))


def check_letter(second, tails, counts):
    e = Values(second, tails)
    height = max(map(h, tails))
    C, A, D, G, R = rises(tails)
    counts["letters"] += 1
    counts["positive_R" if R else "zero_R"] += 1
    if R and R < D:
        counts["R_below_D"] += 1
    if A == C+G-D > 0 and R == D > 0:
        counts["tie_offset_" + str(D-C)] += 1
    p = e.n(0)
    t = e.product(e.product(p, p), p)
    require(e.nodes[t][0] == "s" and e.nodes[e.product(t, t)][0] == "J", tails)
    counts["divergent_sort_conflicts"] += 1
    body = reduce(join, ("x", second)+tails, "y")
    for left in (p, e.n(1), t):
        for right in (p, e.n(1), t):
            lhs = e.product(e.product(p, left), right)
            # Raw substitution into the body, with no specialized A routine.
            rhs = e.eval(("x", body), left, right)
            e.check_equal(lhs, rhs, 16)
            counts["root_contractions"] += 1
    for i in range(1, 4):
        for j in range(3):
            k = e.node("K", i, j)
            actual, b, _ = e.info(e.open(k))
            predicted, _ = records(tails, i-1, j)
            trace, spine = group(second, tails, i, j)
            predicted.add(spine)
            require(actual == predicted, tails, i, j, actual, predicted)
            require(e.left_group(k) == (trace, spine), tails, i, j)
            B = max(i-1, j)
            require(b <= B+height+1 and all(max(z) >= B for z in actual), tails, i, j)
            for v, w in actual:
                if w and abs(v-w) > height+1:
                    require(actual <= {(v,w), (w,v)}, tails, i, j)
            if R and j == 0:
                require((i+R, 0) in actual, tails, i)
            counts["literal_and_left_groups"] += 1
    r = e.node("K", 1, 0)
    for tag, m in [("Q", j) for j in range(3)] + [("Z", j) for j in (1, 2)]:
        v = e.open(e.node(tag, m, r))
        literals, b, z = e.info(v)
        require(e.nodes[v][:2] == ("J", r) and literals == {(1,0)}, tails, tag, m)
        require(b <= (max(1,m) if tag == "Q" else 1), tails, tag, m)
        require(z <= max(height, 0 if tag == "Q" else m+R), tails, tag, m, z)
        counts["unary_openings"] += 1
    counts["largest_letter_DAG"] = max(counts["largest_letter_DAG"], len(e.nodes))
    for op in (e.open, e.product, e.A, e.info):
        op.cache_clear()
    e.by_node.clear()
    e.nodes.clear()


def examples():
    # Three orders of the offset, a fourth at -2, co-located extrema, R < D.
    for D, C, G in ((1,1,1), (2,1,2), (1,2,0), (1,3,-1), (1,1,3)):
        tails = [(power("y", D+1, "x"), "y"), (power("x", C, "y"), "x"),
                 (("x","y"), ("x","y"))]
        if G >= 0:
            tails.append(("x",power("y", G+1, "x")))
        for ts in (tuple(tails), (reduce(join, tails),)):
            require(rises(ts) == (C, 1, max(D,G), G, D), ts, rises(ts))
            yield ts
    yield ((("x","y"), (("y", ("y","x")), "y")),
           (("x","y"),"x"), (("x","y"),("x","y")), ("x", ("y", ("y","x"))))


def main():
    summary = {}
    for second in ("x", "y"):
        counts = Counter()
        for size in range(1, 6):
            for t in trees(size):
                check_letter(second, (t,), counts)
        for ts in examples():
            check_letter(second, ts, counts)
        summary["second_" + second] = counts
    return {"python": sys.version.split()[0],
            "sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "checks": summary}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
