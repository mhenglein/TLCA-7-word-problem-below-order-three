"""d=1 without the periodic case. Product, prefix and trajectory controls."""
from collections import Counter
from functools import cache
import hashlib
import json
from pathlib import Path
import sys
from check import h, power, records, require, rises, trees
from local import Local
from mixed import comb, stripped_length
from hidden import template, is_tie


def core(v):
    r = 0
    while isinstance(v[0], str):
        r += 1
        v = v[1]
    return (r,) + v


def cycle(v):
    if comb(v):
        return False
    r, b, c = core(v)
    return h(b) == 1 and isinstance(c, str)


class Single(Local):
    def __init__(self, v):
        super().__init__((v,))
        self.d, self.v = 1, v
        self.body = ("y", v)

    def A(self, x, y):
        return self.product(y, self.eval(self.v, x, y))

    def wrap(self, v, p):
        for _ in range(p):
            v = self.prefix(v)
        return v

    def release(self):
        for op in (self.block, self.trace, self.open, self.A, self.product, self.info):
            op.cache_clear()
        self.nodes.clear()
        self.by_node.clear()


class Noncomb(Single):
    def __init__(self, v):
        super().__init__(v)
        require(not comb(v) and not cycle(v))
        r, l, b = core(v)
        self.alias = comb(l) and comb(b)
        self.literal = (h(l), h(b)) if self.alias else (1, 0)
        self.extra = r+2
        self.depth = self.extra + (int(comb(l)) if not self.alias else 1+int(h(l)==1))

    def product(self, x, y):
        a, b = self.nodes[x], self.nodes[y]
        if a == ("n", 1) and b[0] == "n":
            if b[1]:
                return self.wrap(self.node("K", 1, b[1]), 2)
            return self.wrap(self.node("K", *self.literal), self.depth)
        return super().product(x, y)

    def open(self, t):
        tag, *args = self.nodes[t]
        if tag == "K" and args[0] == 1:
            w = self.eval(self.v, self.n(0), self.n(args[1]))
            if args[1] == 0:
                require(not self.alias)
                # Use the actual evaluated V(0,0) after removing its prefixes.
                while self.nodes[w][0] == "s":
                    w = self.nodes[w][1]
            else:
                for m in reversed(range(args[1])):
                    w = self.A(self.n(m), w)
            return self.open(w)
        return super().open(t)


def check_noncomb(v, counts):
    e = Noncomb(v)
    a = e.body
    p = e.n(0)
    f = e.product(e.n(1), p)
    r = rises((a,))[-1]
    counts["noncombs"] += 1
    counts["alias" if e.alias else "D"] += 1
    if is_tie(a):
        counts["ties"] += 1
    counts["largest_prefix"] = max(counts["largest_prefix"], e.depth)
    for x in (p, e.n(1), f):
        for y in (p, e.n(1), f):
            e.check_equal(e.product(e.product(p, x), y), e.eval(("x", a), x, y), 24)
            counts["contractions"] += 1
    for i in range(1, 4):
        for j in range(3):
            if (i, j) == (1, 0) and e.alias:
                continue
            u = e.node("K", i, j)
            w = e.open(u)
            require(e.nodes[w][0] == "J", i, j, v)
            target, _ = records((a,), i-1, j)
            if (1, 0) in target:
                target.remove((1, 0))
                target.add(e.literal)
            support, b, z = e.info(w)
            require(target == support and b <= max(i-1, j)+2*h(a)+2, i, j, v)
            if i > 1 and j:
                labels, gaps, swap = template(v, 1)
                seq, stop = e.left_group(u)
                n = sum(gaps)+sum(i-1 if tag == "x" else j for tag in labels)
                require(len(seq) == n and stop == ((j, i-1) if swap else (i-1, j)), v, i, j)
                counts["groups"] += 1
            if not j and r:
                require((i+r, 0) in target)
                counts["jumps"] += 1
            counts["openings"] += 1
    hole = e.node("K", 17, 31)
    for k in range(1, 4):
        w = e.open(e.node("Z", k, hole))
        _, l, b = e.nodes[w]
        require(l == hole and len(e.trace(b)) == k+stripped_length(a), v, k)
        require(e.info(w)[2] <= max(h(a), k+r))
        if r:
            inner = e.walk(w, "R"+"L"*k)
            require(e.info(inner)[2] >= k+r and e.nodes[inner][0] != "s", v, k)
        counts["unary_lengths"] += 1
    counts["largest_DAG"] = max(counts["largest_DAG"], len(e.nodes))
    e.release()


def operators(v):
    letters = ["x", "y"]
    while isinstance(v, tuple):
        letters.append(v[0])
        v = v[1]
    return letters, v


class Comb(Single):
    def __init__(self, v):
        super().__init__(v)
        self.ops, self.last = operators(v)
        self.step = cache(self.step)

    def step(self, i, j):
        """Actual right-to-left evaluation. Only the two stack successes."""
        require(i > 0 and (i, j) != (1, 0))
        value = {"x": i-1, "y": j}
        l = [value[name] for name in self.ops]
        b = value[self.last]
        while l:
            x = l.pop()
            if x == 0:
                b += 1
            elif (x, b) == (1, 0):
                b = len(self.ops)
            else:
                return (x, b), tuple(l)
        raise AssertionError((i, j, self.v))

    def product(self, x, y):
        a, b = self.nodes[x], self.nodes[y]
        if a[0] == b[0] == "n" and a[1] > 0:
            if (a[1], b[1]) == (1, 0):
                return self.n(len(self.ops))
            (i, j), rem = self.step(a[1], b[1])
            if any(rem):
                q = next(m for m, k in enumerate(rem) if k)
                return self.wrap(self.node("K", a[1], b[1]), q+1)
            return self.wrap(self.product(self.n(i), self.n(j)), len(rem))
        if a[0] == "s" and b[0] == "n":
            return self.product(a[1], self.A(a[1], y))
        return super().product(x, y)

    def open(self, t):
        tag, *args = self.nodes[t]
        if tag == "J":
            return t
        require(tag == "K")
        (i, j), rem = self.step(*args)
        require(any(rem))
        w = self.product(self.n(i), self.n(j))
        for m in reversed(rem):
            w = self.product(self.n(m), w)
        while self.nodes[w][0] == "s":
            w = self.nodes[w][1]
        require(self.nodes[w][0] == "J")
        return w


def check_comb(v, counts):
    e = Comb(v)
    counts["combs"] += 1
    k = len(e.ops)
    alpha = e.ops[-1]
    u = 0
    while e.ops[-1-u] == alpha:
        u += 1
    positions = [i for i, x in enumerate(e.ops) if x == alpha]
    gap = positions[-1]-positions[-2]-1
    for i in range(1, 8):
        for j in range(8):
            if (i, j) == (1, 0):
                continue
            s, t = (i-1, j) if alpha == "x" else (j, i-1)
            expected = ((s, t) if s and t else (t, t+u) if not s
                        else (s, 0) if s > 1 else (1, k+gap))
            w, rest = e.step(i, j)
            require(w == expected, v, i, j)
            counts["first_undefined"] += 1
            seen = set()
            now = (i, j)
            stops = []
            for _ in range(200):
                if alpha == "y" and now in seen:
                    require((1, u+1) in seen, v, i, j, now)
                    counts["finite_cycles"] += 1
                    break
                if alpha == "x" and now[0] == 2 and now[1] >= 2:
                    stops.append(now[1])
                    if len(stops) == 4:
                        require(all(b-a == u for a, b in zip(stops, stops[1:])))
                        counts["progressions"] += 1
                        break
                seen.add(now)
                now, _ = e.step(*now)
            else:
                raise AssertionError(("inconclusive", v, i, j))
    sample = range(3) if h(v) <= 3 else range(1)
    for a0 in sample:
        for b0 in sample:
            x, y = e.n(a0), e.n(b0)
            e.check_equal(e.product(e.prefix(x), y), e.eval(("x", e.body), x, y), 24)
            counts["comb_contractions"] += 1
    counts["largest_DAG"] = max(counts["largest_DAG"], len(e.nodes))
    e.step.cache_clear()
    e.release()


def main():
    counts = Counter()
    for size in range(2, 6):
        for v in trees(size):
            if comb(v):
                check_comb(v, counts)
            elif cycle(v):
                counts["periodic_excluded"] += 1
            else:
                check_noncomb(v, counts)
    xy, yx = ("x", "y"), ("y", "x")
    pair = ((power("y", 2, "x"), "y"), (xy, "x"))
    for v in (pair, (pair, (("y", xy), ("x", ("y", yx)))),
              ((("y", xy), ("x", ("y", yx))), pair)):
        check_noncomb(v, counts)
    sources = (Path(__file__).with_name(n) for n in
               ("one.py", "hidden.py", "mixed.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
