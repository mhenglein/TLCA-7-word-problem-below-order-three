"""Diagonal controls. The written decision uses unbounded proof arguments."""
from collections import Counter
from functools import cache, reduce
import hashlib
import json
from pathlib import Path
import sys
from check import h, join, power, records, require, rises, subtrees, trees
from local import Local


class Comb(Local):
    def __init__(self, args):
        super().__init__(args)
        self.height = max(map(h, args))
        self.body = reduce(join, ("x",)+args, "y")
        self.yy = {power("y", u, "y"): u for u in range(1, self.height+1)}
        self.first = cache(self.first)
        self.smax = cache(self.smax)

    def prefix_many(self, k, v):
        for _ in range(k):
            v = self.prefix(v)
        return v

    def strip(self, v):
        k = 0
        while self.nodes[v][0] == "s":
            v = self.nodes[v][1]
            k += 1
        return k, v

    def A(self, x, y):
        w = self.product(y, x)
        q, r = self.strip(y)
        for t in self.tails:
            if q and t in self.yy:
                a = self.node("S", q, r)
                for _ in range(self.yy[t]-1):
                    a = self.product(y, a)
            else:
                a = self.eval(t, x, y)
            w = self.product(w, a)
        return w

    def product(self, x, y):
        if self.d == 2 and self.nodes[x] == ("n", 1) and self.nodes[y] == ("n", 0):
            return self.prefix_many(2, self.node("K", 1, 0))
        return super().product(x, y)

    def open(self, t):
        sym, *v = self.nodes[t]
        if sym == "S":
            a = self.prefix_many(*v)
            return self.product(a, a)
        if self.d == 2 and (sym, *v) == ("K", 1, 0):
            p = self.n(0)
            return self.open(self.A(p, self.eval(self.tails[0], p, p)))
        return super().open(t)

    def check_equal(self, a, b, fuel):
        if a != b and self.nodes[a][0] == "S" and self.nodes[a][:2] == self.nodes[b][:2]:
            require(fuel, "inconclusive", self.tails)
            return self.check_equal(self.nodes[a][2], self.nodes[b][2], fuel-1)
        return super().check_equal(a, b, fuel)

    def block(self, j):
        def token(t):
            if t == "x":
                return j
            if not j and t == power("x", h(t), "x"):
                return h(t)
            return None
        return tuple(token(v) for v in reversed(self.tails)) + (j,)

    def trace(self, v):
        if self.nodes[v][0] == "S":
            return (None,) + self.trace(self.nodes[v][2])
        return super().trace(v)

    def parses(self, m, word):
        # All splittings. Extra singletons through h may also occur within a group.
        reached = {0}
        for k, c in enumerate(word):
            if k not in reached:
                continue
            if c is None or c <= self.height or c >= m:
                reached.add(k+1)
            for t in range(max(m, 1), 1+(len(word)-k)//self.d):
                end = k+t*self.d
                full = tuple(a for j in range(t) for a in self.block(j))
                if word[k:end-1] == full[:-1] and word[end-1] in (None, full[-1]):
                    reached.add(end)
        return len(word) in reached

    def first(self, v):
        sym, *args = self.nodes[v]
        if sym == "K":
            return tuple(args)
        require(sym != "n", self.tails, v)
        return self.first(args[0] if sym == "J" else args[-1])

    def smax(self, v):
        sym, *args = self.nodes[v]
        if sym in ("n", "K"):
            return 0
        if sym == "J":
            return max(map(self.smax, args))
        return max(args[0] if sym == "S" else 0, self.smax(args[-1]))

    def principal(self, v, hole, counts, seen):
        # Inspect every rigid subterm containing the distinguished literal.
        if v in seen:
            return
        seen.add(v)
        sym, *args = self.nodes[v]
        if sym in ("n", "K"):
            return
        if sym != "s" and hole in self.info(v)[0]:
            require(self.first(v) == hole, self.tails, self.nodes[v])
            counts["principal_tests"] += 1
        for child in (args if sym == "J" else args[-1:]):
            self.principal(child, hole, counts, seen)

    def good_route(self, root, dest):
        # Search all syntactic descents with the left-literal condition.
        todo, visited = [root], set()
        while todo:
            item = todo.pop()
            if item in visited:
                continue
            visited.add(item)
            sym, *args = self.nodes[item]
            if sym == "n" or self.first(item) not in (dest, dest[::-1]):
                continue
            if sym == "K":
                if tuple(args) == dest:
                    return True
                continue
            todo.extend(args if sym == "J" else args[-1:])
        return False


def non_diagonal(pairs):
    return {item for item in pairs if item[0] != item[1]}


def test_k(e, i, j, R, counts):
    k = e.node("K", i, j)
    w = e.open(k)
    support, b, _ = e.info(w)
    B = max(i-1, j)
    is_d = e.d == 2 and (i, j) == (1, 0)
    require(e.nodes[w][0] == "J", e.tails, i, j)
    require(b <= (2*e.height+2 if is_d else B+e.height+1), e.tails, i, j)
    pred, obs = records(e.tails, i-1, j)
    if j:
        pred.add((j, i-1))
    elif is_d:
        pred = {(e.height, 0)}
    elif obs[0] is not None:
        pred.add((i, obs[0]))
    require(non_diagonal(pred) == non_diagonal(support), e.tails, i, j, pred, support)
    if any(max(p) < B for p in support):
        counts["smaller_literal"] += 1
    start = tuple(c for l in range(i-1) for c in e.block(l))
    if j:
        initial = start + tuple(reversed(obs[1:])) + (None,)
        require(e.first(w) == (j, i-1) and e.trace(w) == initial,
                e.tails, i, j, e.first(w), e.trace(w), initial)
        counts["positive_groups"] += 1
        if i > 1:
            require(b <= max(B, e.height) and all(max(p) <= B for p in support),
                    e.tails, i, j, support)
            if i-1 != j and ("x", "y") in set(subtrees(e.body)):
                require(e.good_route(w, (i-1, j)), e.tails, i, j)
                counts["selected_routes"] += 1
    else:
        if R:
            require((i+R, 0) in support, e.tails, i)
            counts["F_jumps"] += 1
        if i > 1:
            first = start if e.d >= 3 else start[:-1]+(None,)
            require(e.trace(w)[:len(first)] == first, e.tails, i, first)
            again = e.walk(k, "L"*(e.d*i-2))
            require(e.trace(e.open(again))[:len(start)] == start, e.tails, i, start)
            counts["second_F_runs"] += 1
    if not j or i == 1:
        require(all(not f or abs(2*(g-f)-1) <= 4*e.height+7 for g, f in support),
                e.tails, i, j, support)
    counts["K_openings"] += 1


def test_unaries(e, R, counts):
    hole = (19, 23)
    z = e.node("K", *hole)
    safe, principal = set(), set()
    for kind in ("S", "Z", "Q"):
        for j in range(0 if kind == "Q" else 1, 4):
            root = e.node(kind, j, z)
            w = e.open(root)
            require(e.nodes[w][:2] == ("J", z), e.tails, kind, j)
            literals, _, zmax = e.info(w)
            added = literals - {hole}
            require(hole in literals and all(t == u <= j and kind == "Q" for t, u in added),
                    e.tails, kind, j, literals)
            if added:
                counts["Q_with_new_constants"] += 1
            H = e.d+e.height+2
            require(zmax <= max(H, j+R if kind == "Z" else 0), e.tails, kind, j, zmax)
            r = e.nodes[w][2]
            if kind == "S":
                require(e.smax(w) <= j and not zmax, e.tails, kind, j)
                require(len(e.trace(r)) == e.d*j, e.tails, kind, j)
            elif kind == "Z":
                require(len(e.trace(r)) == e.d*(j+1)-1, e.tails, kind, j)
                if R and j+R > e.height:
                    require(zmax == j+R, e.tails, j, zmax, R)
                if e.smax(w) > j+R:
                    counts["S_exceeds_Z_rise"] += 1
            e.safety(w, counts, safe)
            e.principal(w, hole, counts, principal)
            counts["unary_rules"] += 1
    for j in range(3):
        for q in range(3):
            t = e.prefix_many(q, z)
            for a, b in ((e.n(j), t), (t, e.n(j))):
                w = e.product(a, b)
                literals = e.info(w)[0]
                require(hole in literals and all(i == l <= j for i, l in literals-{hole}),
                        e.tails, j, q, literals)
                require(e.parses(j, e.trace(w)), e.tails, j, q, e.trace(w))
                e.safety(w, counts, safe)
                e.principal(w, hole, counts, principal)
                counts["mixed_products"] += 1


def cases():
    x, y = "xy"
    X, Y = (x, x), (y, y)
    xx, yy = (x, X), (y, Y)
    for u in range(1, 5):
        yield (power(x, u, x),)
    for size in range(1, 5):
        for w in trees(size):
            yield w, X
            yield w, Y
            yield X, w
    for v in (X, xx):
        for w in (X, xx, Y, yy):
            yield v, w
    rise = ((y, (y, x)), y)
    for w in (rise, (x, (y, x)), ((x, y), rise), (rise, y)):
        yield w, Y, X
        yield X, yy, w
        yield (y, x), xx, w, Y


def check_case(args, counts):
    e = Comb(args)
    R = rises(args)[-1]
    counts["letters"] += 1
    if R:
        counts["positive_R"] += 1
    p = e.n(0)
    t = e.product(e.n(1), p)
    if args[0] in ("x", "y"):
        require(e.nodes[t][0] == "s" and e.nodes[e.product(t, t)][0] == "J", args)
        counts["divergent_sort_conflicts"] += 1
    for x in (p, e.n(1), t):
        for y in (p, e.n(1), t):
            e.check_equal(e.product(e.product(p, x), y), e.eval(("x", e.body), x, y), 32)
            counts["root_contractions"] += 1
    for i in range(1, 4):
        for j in range(3):
            test_k(e, i, j, R, counts)
    test_unaries(e, R, counts)
    counts["peak_DAG"] = max(counts["peak_DAG"], len(e.nodes))
    for op in (e.block, e.trace, e.open, e.A, e.product, e.info, e.smax, e.first):
        op.cache_clear()
    e.by_node.clear()
    e.nodes.clear()


def check_small_overlap(u, counts):
    e = Comb((power("x", u, "x"),))
    f = u+1

    def read(i):
        cur = e.node("K", i, u+2)
        observed = []
        for _ in range(2*f+1):
            _, cur, right = e.nodes[e.open(cur)]
            row = e.nodes[right]
            observed.append(row[1] if row[0] == "n" else None)
        return observed

    left, right = read(f), read(f+2)
    require(left[:-1] == right[:-1] and left[-2] == u, u, left, right)
    require(left[-1] == 0 and right[-1] is None, u, left, right)
    counts["wrong_shorter_match"] += 1
    counts["peak_DAG"] = max(counts["peak_DAG"], len(e.nodes))


def main():
    counts = Counter()
    for args in cases():
        check_case(args, counts)
    for u in range(1, 7):
        check_small_overlap(u, counts)
    src = (Path(__file__).with_name(n) for n in ("diagonal.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
