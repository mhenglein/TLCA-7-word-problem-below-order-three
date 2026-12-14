"""Bounded checks of delayed final layers, both off-diagonal columns and ties."""
from collections import Counter
from functools import cache
from pathlib import Path
import hashlib
import json
import sys
from check import power, records, require, subtrees
from nested import Nested, weight


class Both(Nested):
    def product(self, a, b):
        tag, j, *_ = self.nodes[a]
        if tag != "n" or j == 0 or self.nodes[b][0] == "n":
            return super().product(a, b)
        for i in reversed(range(1, j)):
            b = self.A(self.n(i), b)
        return self.prefix(self.node("U", *self.strip(b)))

    def open(self, a):
        tag, *args = self.nodes[a]
        if tag == "U":
            return self.A(self.n(0), self.prefix_many(*args))
        return super().open(a)

    def trace(self, a):
        if self.nodes[a][0] == "U":
            return self.trace(self.open(a))
        return super().trace(a)

    def check_equal(self, a, b, fuel):
        if a != b and self.nodes[a][0] == "U" and self.nodes[a][:2] == self.nodes[b][:2]:
            require(fuel, "inconclusive", self.tails)
            return self.check_equal(self.nodes[a][2], self.nodes[b][2], fuel-1)
        return super().check_equal(a, b, fuel)

    def uses(self, a):
        tag, *args = self.nodes[a]
        if tag in ("K", "n"):
            return frozenset()
        if tag == "J":
            return self.uses(args[0]) | self.uses(args[1])
        seen = self.uses(args[-1])
        if tag in ("Z", "U"):
            return seen | {(tag, args[0]+int(tag == "Z"), args[1])}
        return seen


@cache
def variants(n):
    if n == 1:
        return "x", "y"
    return tuple((a, b) for i in range(1, n) for a in variants(i) for b in variants(n-i))


def jumps(c, a, r, g):
    # Supply a designated record of each type on the two assignments.
    x, y = "xy"
    lo = (x, x)
    return ((lo, power(x, a, y)), (power(x, c, y), x),
            ((y, y), power(y, g+1, x)), (power(y, r+1, x), y))


def examples():
    for n in range(2, 6):
        for v in variants(n):
            if ("x", "x") in set(subtrees(v)):
                yield (v,)
                yield "x", v
    for t in ((1, 1, 1, 1), (1, 1, 2, 2), (2, 1, 1, 0),
              (0, 1, 1, 2), (2, 2, 1, 1), (2, 1, 0, -1),
              (0, 0, 0, 2), (1, 2, 1, 1), (1, 1, 1, 2),
              (0, 0, 1, 1), (1, 0, 0, 1), (2, 0, 1, 2)):
        yield jumps(*t)
    yield ((("x", "x"), "y"), (("y", "y"), power("y", 3, "x")))
    yield ((("x", "x"), ("x", "x")), (("y", "y"), ("x", "y")))


def offsets(e):
    eps = ("x", "y") in set(subtrees(e.body))
    n = 3*e.height+20

    def row(x, y, floor):
        pairs, _ = records((e.body,), x, y)
        f = max([0]+[p-n for p, q in pairs if q == 0])
        w = max([floor]+[weight(p, q, eps)-n for p, q in pairs
                         if q and min(p, q) <= e.height < max(p, q)])
        return f, w

    return eps, *row(0, n, 0), *row(n-1, 0, -e.height-2)


def classify(c, a, r, g):
    if not r:
        return "E_only" if max(a, c+g) else "closed"
    if max(a, c+g-r) == 0:
        return "F_only"
    return "F_then_E" if a > c+g-r else "E_then_F" if a < c+g-r else "tie"


def check_k(e, i, j, eps, C, R, counts):
    bound = 2*e.height+2
    k = e.node("K", i, j)
    w = e.open(k)
    support, b, _ = e.info(w)
    B = max(i-1, j)
    pred, _ = records((e.body,), i-1, j)
    if (i, j) != (1, 0) or e.d != 2:
        require(pred <= support and b <= B+e.height+1, e.tails, i, j, pred, support, b)
        require(all(p == q or max(p, q) <= bound for p, q in support-pred),
                e.tails, i, j, support, pred)
    else:
        require(b <= bound, e.tails, support, b)
    if j:
        require(e.first(w) == (j, i-1), e.tails, i, j, e.first(w))
        _, obs = records(e.tails, i-1, j)
        blocks = tuple(c for l in range(i-1) for c in e.block(l))
        require(e.trace(w) == blocks+tuple(reversed(obs[1:]))+(None,), e.tails, i, j)
        if i == 1:
            require((j+C, 0) in support, e.tails, j, C, support)
            counts["E_jump"] += 1
        else:
            require(b <= max(B, e.height), e.tails, i, j, b)
            extra = {(p, q) for p, q in support if p != q and (p, q) not in pred}
            if extra:
                counts["small_extra_off_diagonal"] += 1
            require(all(max(p, q) <= e.height for p, q in extra),
                    e.tails, support, i, j)
            require(all(p == q or (p, q) in ((i-1, j), (j, i-1)) for p, q in pred),
                    e.tails, pred, i, j)
            if eps and i-1 != j:
                length = e.route(w, i, j, False)
                require(length is not None and i-1 <= length <=
                        10*(e.d+1)*(e.height+2)*max(i, j), e.tails, i, j, length)
                counts["chosen_paths"] += 1
                if e.route(w, i, j, True) is None:
                    counts["diagonal_required"] += 1
    elif i > 1:
        if R:
            require((i+R, 0) in support, e.tails, i, R, support)
            counts["F_jump"] += 1
        start = e.walk(k, "L"*(e.d*i-2))
        expected = tuple(c for m in range(i-1) for c in e.block(m))
        require(e.trace(e.open(start))[:len(expected)] == expected, e.tails, i)
        counts["F_second_run"] += 1
    counts["K_openings"] += 1


def test_direct(e, counts):
    eps, c, a, r, g = offsets(e)
    stage = classify(c, a, r, g)
    counts["letters"] += 1
    counts[stage] += 1
    if e.tails == jumps(1, 1, 1, 1):
        require((c, a, r, g) == (1, 1, 1, 1))
        for i in (2, 3):
            for source in ((i, 0), (1, i)):
                w = e.open(e.node("K", *source))
                require({(1, i+1), (i+1, 0)} <= e.info(w)[0], i, source)
                counts["both_K_exits"] += 1
    if e.tails == ((("x", "x"), ("x", ("x", "x"))),):
        require((1, 2) in e.info(e.open(e.node("K", 2, 1)))[0])
        require(weight(2, 1, eps) == 1 and weight(1, 2, eps) == 2)
        counts["small_weight_increase"] += 1
    zero = e.n(0)
    t = e.product(e.n(1), zero)
    for x in (zero, e.n(1), t):
        for y in (zero, e.n(1), t):
            e.check_equal(e.product(e.product(zero, x), y), e.eval(("x", e.body), x, y), 192)
            counts["root_contractions"] += 1
    for i in (1, 2, 3):
        for j in (0, 1, 2):
            check_k(e, i, j, eps, c, r, counts)
    z = e.node("K", 41, 43)
    seen = set()
    for tag in ("U", "Z", "S", "Q"):
        for m in range(int(tag in ("S", "Z")), 4):
            root = e.node(tag, m, z)
            w = e.open(root)
            require(e.nodes[w][0] == "J", e.tails, tag, m)
            literals = e.info(w)[0]
            require((41, 43) in literals and all(i == j or max(i, j) <= 2*e.height+2
                                                for i, j in literals-{(41, 43)}),
                    e.tails, tag, m, literals)
            if tag == "U":
                require(e.walk(root, "L"*e.d) == z, e.tails, m)
                require(e.trace(w) == e.block(0)[:-1]+(None if m else 0,), e.tails, m)
                if ("U", m, z) in e.uses(w):
                    counts["self_requests"] += 1
            else:
                require(e.walk(root, "L") == z, e.tails, tag, m)
            if tag in ("U", "Z"):
                index = m+int(tag == "Z")
                f, p = (c, a) if tag == "U" else (r, g)
                if f and index+f >= 2:
                    require(("Z", index+f, z) in e.uses(w), e.tails, tag, m)
                    counts["direct_Z_exits"] += 1
                if p > 0 and index >= 2:
                    require(("U", index+p, z) in e.uses(w), e.tails, tag, m, e.uses(w))
                    counts["direct_U_exits"] += 1
                if index >= 2 and stage == "tie":
                    require(("Z", index+f, z) in e.uses(w), e.tails, tag, m)
                    require(("U", index+p, z) in e.uses(w), e.tails, tag, m)
                    counts["both_unary_exits"] += 1
            e.safety(w, counts, seen)
            counts["unary_openings"] += 1
    for j in (1, 2, 3):
        for p in range(4):
            v = e.prefix_many(p, z)
            for right, w in enumerate((e.product(e.n(j), v), e.product(v, e.n(j)))):
                count = 1 if right else e.d*j
                require(e.walk(e.strip(w)[1], "L"*count) == z, e.tails, j, p, right)
                require(e.parses(j, e.trace(w)), e.tails, j, p, right)
                require(all(k == "U" for k, _, _ in e.uses(w)), e.tails, j, p, right)
                e.safety(w, counts, seen)
                counts["mixed_products"] += 1
    counts["peak_DAG"] = max(counts["peak_DAG"], len(e.nodes))
    e.clear()


def test_high(e, counts):
    # Independent evaluator. Retain only stacks or the triple consisting
    # of prefix count, whether the stripped root is z, and label support.
    @cache
    def prod(a, b):
        if a == 0:
            return b+1 if type(b) is int else (b[0]+1, *b[1:])
        if type(a) is int:
            if type(b) is int:
                return (2 if (e.d, a, b) == (2, 1, 0) else 1, False, frozenset())
            for i in reversed(range(1, a)):
                b = visit(e.body, i, b)
            return 1, False, b[2] | {("U", b[0], b[1])}
        p, hole, support = a
        if type(b) is not int:
            return 0, False, support | b[2]
        if p < 2:
            return 0, False, support
        if b == 0:
            return 0, False, support | {("Z", p, hole)}
        v = visit(e.body, (p-1, hole, support), b)
        return 0, False, support | v[2]

    def visit(t, x, y):
        if t == "x":
            return x
        if t == "y":
            return y
        return prod(visit(t[0], x, y), visit(t[1], x, y))

    eps, c, a, r, g = offsets(e)
    H = 8*(e.height+e.d+3)
    n = H+2*e.height+10
    z = n, True, frozenset()
    for l in (1, 2, 3):
        for right, w in enumerate((prod(l, z), prod(z, l))):
            f = n+(0 if eps else 1-l)-right
            require(("U", f, True) in w[2], e.tails, l, right, f, w)
            require(all(k == "U" and (i <= H or (i <= f and v)) for k, i, v in w[2]),
                    e.tails, l, right, w)
            counts["high_mixed"] += 1
    for x, y, f, p in ((0, z, c, a), ((n-1, True, frozenset()), 0, r, g)):
        actual = visit(e.body, x, y)[2]
        pairs, _ = records((e.body,), x if type(x) is int else x[0], y if type(y) is int else y[0])
        want = {("Z", i, True) for i, j in pairs if j == 0 and i > H}
        want.update(("U", weight(i, j, eps), True) for i, j in pairs if j and
                    min(i, j) <= e.height and max(i, j) > H)
        seen = {entry for entry in actual if entry[1] > H}
        require(want <= seen, e.tails, want, seen)
        if seen != want:
            counts["additional_lower_U"] += 1
        for k, i, hole in seen:
            require(hole and i <= n+(f if k == "Z" else p), e.tails, k, i, f, p)
            require((k, i, True) in want or
                    (k == "U" and any(t == "U" and j > i for t, j, _ in want)),
                    e.tails, k, i, want)
        if f > 0 or x == 0:
            require(("Z", n+f, True) in actual, e.tails)
        if p > 0 or (x != 0 and p > -e.height-2):
            require(("U", n+p, True) in actual, e.tails)
        counts["high_rules"] += 1
    prod.cache_clear()


def main():
    sys.setrecursionlimit(5000)
    counts = Counter()
    for args in dict.fromkeys(examples()):
        e = Both(args)
        test_high(e, counts)
        test_direct(e, counts)
    src = (Path(__file__).with_name(n)
           for n in ("both.py", "nested.py", "diagonal.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
