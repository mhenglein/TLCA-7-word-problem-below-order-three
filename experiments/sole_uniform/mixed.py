"""Controls for A with a nonleaf first argument, and the symbolic rise tests."""
from collections import Counter
from functools import reduce
import hashlib
import json
from pathlib import Path
import sys
from check import h, join, power, records, require, rises, subtrees, trees
from local import Local


class Mixed(Local):
    def __init__(self, args):
        super().__init__(args)
        self.d = len(args)
        self.twice = self.d == 2 and comb(args[0])
        self.body = reduce(join, args, "y")

    def product(self, x, y):
        if self.twice and self.nodes[x] == ("n", 1) and self.nodes[y] == ("n", 0):
            return self.prefix(self.prefix(self.node("K", 1, 0)))
        return super().product(x, y)

    def A(self, x, y):
        b = y
        for v in self.tails:
            b = self.product(b, self.eval(v, x, y))
        return b

    def open(self, t):
        if self.twice and self.nodes[t] == ("K", 1, 0):
            p = self.n(0)
            tag, j = self.nodes[self.eval(self.tails[0], p, p)]
            require(tag == "n" and j == h(self.tails[0]), self.tails)
            b = self.eval(self.tails[1], p, p)
            for i in reversed(range(j+1)):
                b = self.A(self.n(i), b)
            return self.open(b)
        return super().open(t)


def comb(t):
    return isinstance(t, str) or (isinstance(t[0], str) and comb(t[1]))


def stripped_length(t):
    if t == "x":
        return 0
    return stripped_length(t[1]) if t[0] == "y" else 1+stripped_length(t[0])


def shifted(body, i, j):
    if not i and not j:
        return records((body,), 0, 0)[0]
    observed, _ = records((body,), int(i > 0), int(j > 0))
    if i and j:
        occurrences = set(subtrees(body))
        return {(p, q) for p, q, name in ((i, j, ("x", "y")), (j, i, ("y", "x")))
                if name in occurrences}
    extra = i+j-1
    return {(p+extra, q+extra if q else q) for p, q in observed}


def check_openings(e, counts):
    v, body, height = e.tails, e.body, h(e.body)
    rise = rises((body,))[-1]
    counts["lists"] += 1
    if e.twice:
        counts["double_prefix"] += 1
    if rise:
        counts["positive_R"] += 1
    if rise and not max(rises((w,))[-1] for w in v):
        counts["external_rise"] += 1
    z = e.node("K", 17, 31)
    p = e.n(0)
    t = e.product(e.n(1), p)
    for x in (p, e.n(1), t):
        for y in (p, e.n(1), t):
            e.check_equal(e.product(e.product(p, x), y), e.eval(("x", body), x, y), 24)
            counts["root_contractions"] += 1
    for i in range(1, 4):
        for j in range(3):
            b = e.open(e.node("K", i, j))
            require(e.nodes[b][0] == "J", v, i, j)
            support, upper, _ = e.info(b)
            if e.twice and i == 1 and not j:
                predicted, (number,) = records((v[1],), 0, 0)
                if number is not None:
                    predicted |= shifted(body, h(v[0]), number)
                require(upper <= 2*height+1, v)
            else:
                predicted = shifted(body, i-1, j)
                require(upper <= max(i-1, j)+height, v, i, j)
            require(predicted == support, v, i, j, predicted, support)
            if not j and rise:
                jump = i+rise
                if e.twice and i == 1 and v[1] == "y":
                    jump += rise
                require((jump, 0) in support, v, i, jump)
                counts["F_jumps"] += 1
            counts["K_openings"] += 1
    for sym, j in [("Q", i) for i in range(3)] + [("Z", 1), ("Z", 2)]:
        u = e.node(sym, j, z)
        w = e.open(u)
        support, b, zm = e.info(w)
        require(support == {(17, 31)} and e.nodes[w][:2] == ("J", z), v, sym, j)
        require(b == 31 and zm <= max(height, j+rise if sym == "Z" else 0), v, sym, j)
        counts["unary_rules"] += 1
        if sym == "Z" or j == 0:
            right = e.nodes[w][2]
            require(len(e.trace(right)) == e.d*j+stripped_length(body), v, j)
            if sym == "Z" and rise:
                inner = e.walk(u, "R" + "L"*(e.d*j))
                require(e.info(inner)[2] >= j+rise, v, j)
                counts["higher_Z_in_layer"] += 1
            counts["lengths"] += 1
    counts["largest_DAG"] = max(counts["largest_DAG"], len(e.nodes))
    for op in (e.block, e.trace, e.open, e.A, e.product, e.info):
        op.cache_clear()
    e.by_node.clear()
    e.nodes.clear()


def lists():
    for size in (2, 3, 4):
        for v in trees(size):
            for w in ("x", "y", ("x", "y"), ("y", "x")):
                yield v, w
                yield v, w, "y"
    g = (power("y", 2, "x"), "y")
    for v in (g, ("y", g), (g, "x"), power("y", 2, "x")):
        yield v, "y"
        yield ("y", "x"), v
        yield ("x", "y"), "y", v


def main():
    counts = Counter()
    for args in lists():
        check_openings(Mixed(args), counts)
    sources = (Path(__file__).with_name(n) for n in ("mixed.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
