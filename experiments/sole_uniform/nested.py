"""Direct DAG controls for arbitrary y y. Numerical bounds use a separate evaluator."""
from collections import Counter, deque
from functools import cache
from pathlib import Path
import hashlib
import json
import sys
from check import h, power, records, require, subtrees
from diagonal import Comb


@cache
def variants(n):
    if n == 1:
        return ("x", "y")
    return tuple((l, r) for i in range(1, n) for l in variants(i)
                 for r in variants(n-i) if (l, r) != ("x", "x"))


def weight(i, j, xy):
    return max(i-1, j) if xy else max(i-j, j-i+1)


def predict(body, height):
    # Read actual numbers far enough from the low interval to classify each pair.
    i = 2*height+20
    eps = ("x", "y") in set(subtrees(body))
    A, _ = records((body,), 0, i)
    B, _ = records((body,), i-1, 0)
    C = max(p-i for p, q in A if not q and p >= i)
    R = max([0]+[p-i for p, q in B if not q])
    G = max([-height-2]+[weight(p, q, eps)-i for p, q in B
                         if q and min(p, q) <= height < max(p, q)])
    require(eps or C == 0, body)
    require(not any(q and min(p, q) <= height < max(p, q) for p, q in A), body)
    for p, q in B:
        if q and min(p, q) <= height < max(p, q):
            w = weight(p, q, eps)
            # Compare to explicit swaps and first-index decrements.
            while p > 1:
                p, q = ((p-1, q) if eps and q >= p-1 else (q, p-1))
            require(q == w, p, q, w)
    return eps, C, R, G, max(R, C+G)


class Nested(Comb):
    def __init__(self, args):
        super().__init__(args)
        self.uses = cache(self.uses)
        self.check_equal = cache(self.check_equal)

    def A(self, x, y):
        def visit(tree):
            if tree == "x":
                return x
            if tree == "y":
                return y
            if tree == ("y", "y"):
                q, r = self.strip(y)
                if q:
                    return self.node("S", q, r)
            return self.product(visit(tree[0]), visit(tree[1]))

        return visit(self.body)

    def uses(self, v):
        sym, *args = self.nodes[v]
        if sym in ("n", "K"):
            return frozenset()
        if sym == "J":
            return self.uses(args[0]) | self.uses(args[1])
        names = self.uses(args[-1])
        if sym == "Z":
            return names | {tuple(args)}
        return names

    def route(self, w, i, j, strict):
        # Syntactic route below the opening, choosing unary parameters by left.
        dest = (i-1, j)
        todo, visited = deque([(w, 0)]), set()
        while todo:
            v, k = todo.popleft()
            if v in visited:
                continue
            visited.add(v)
            sym, *args = self.nodes[v]
            if sym == "n":
                continue
            p = self.first(v)
            if p not in (dest, dest[::-1]) and (strict or p[0] != p[1]):
                continue
            if sym == "K":
                if tuple(args) == dest:
                    return k
                continue
            todo.extend((a, k+1) for a in (args if sym == "J" else args[-1:]))
        return None

    def clear(self):
        for op in (self.block, self.trace, self.open, self.A, self.product, self.info,
                   self.smax, self.first, self.uses, self.check_equal):
            op.cache_clear()
        self.by_node.clear()
        self.nodes.clear()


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
            require(all(p == q or (p, q) in ((i-1, j), (j, i-1)) for p, q in support),
                    e.tails, support, i, j)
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


def check_unary(e, eps, C, rho, counts):
    hole = (29, 31)
    z = e.node("K", *hole)
    H = 6*e.height+2*e.d+20
    seen = set()
    for sym in ("S", "Z", "Q"):
        for m in range(0 if sym == "Q" else 1, 4):
            w = e.open(e.node(sym, m, z))
            require(e.nodes[w][:2] == ("J", z), e.tails, sym, m)
            support, _, zmax = e.info(w)
            require(hole in support and all(p == q or max(p, q) <= 2*e.height+2
                                            for p, q in support-{hole}), e.tails, sym, m)
            require(zmax <= max(H, m+rho if sym == "Z" else 0), e.tails, sym, m, zmax)
            require(all(i <= H or v == z for i, v in e.uses(w)), e.tails, sym, m)
            if sym == "Z" and rho:
                require((m+rho, z) in e.uses(w), e.tails, m, rho, e.uses(w))
                counts["Z_jumps"] += 1
            if sym == "S":
                require(not zmax and e.smax(w) <= m, e.tails, m)
            e.safety(w, counts, seen)
            counts["unary_openings"] += 1

    for j in range(1, 3):
        for p in range(1, 5):
            a = C-1 if eps else -j
            b = e.prefix_many(p, z)
            for right, w in enumerate((e.product(e.n(j), b), e.product(b, e.n(j)))):
                f = p+a-right
                if f > 0 and (not right or p > 1):
                    require((f, z) in e.uses(w), e.tails, j, p, right, f, e.uses(w))
                    counts["mixed_witnesses"] += 1
                require(all(t <= H or (t <= f and v == z) for t, v in e.uses(w)),
                        e.tails, j, p, right)
                require(e.parses(j, e.trace(w)), e.tails, j, p, right)
                e.safety(w, counts, seen)
                counts["mixed_products"] += 1


# Independent summary of products for high prefixes. A nonstack is a triple
# (prefix count, stripped root is the hole, Z occurrences with parameter flags).
# The two-nonstack clause uses retention and absence of new Z from the proof.
def high_test(e, eps, C, rho, counts):
    @cache
    def prod(a, b):
        if a == 0:
            return b+1 if type(b) is int else (b[0]+1, *b[1:])
        if type(a) is int:
            if type(b) is int:
                return (2 if (e.d, a, b) == (2, 1, 0) else 1, False, frozenset())
            v = b
            for i in reversed(range(a)):
                v = visit(e.body, i, v)
            return 1, False, v[2]
        p, hole, support = a
        if type(b) is not int:
            return 0, False, support | b[2]
        if p <= 1:
            return 0, False, support
        if b == 0:
            return 0, False, support | {(p-1, hole)}
        extra = visit(e.body, (p-1, hole, support), b)
        return 0, False, support | extra[2]

    def visit(t, a, b):
        if t == "x":
            return a
        if t == "y":
            return b
        return prod(visit(t[0], a, b), visit(t[1], a, b))

    H = 6*e.height+2*e.d+20
    for m in (H+1, 2*H):
        z = m, True, frozenset()
        zs = visit(e.body, z, 0)[2]
        require(all(i <= H or (v and i <= m+rho) for i, v in zs), e.tails, m, zs, rho)
        # The maximum includes a floor at zero. Only a positive rise requires a witness.
        require(not rho or (m+rho, True) in zs, e.tails, m, zs, rho)
        counts["high_Z_tests"] += 1
        for j in (1, 2, 3):
            for right, w in enumerate((prod(j, z), prod(z, j))):
                f = m+(C-1 if eps else -j)-right
                require(all(i <= H or (v and i <= f) for i, v in w[2]), e.tails, m, f)
                require((f, True) in w[2], e.tails, m, f, w[2])
                counts["high_mixed_tests"] += 1
    prod.cache_clear()


def cases(wide=False):
    x, y = "xy"
    for size in range(2, 6):
        for v in variants(size):
            if (y, y) in set(subtrees(v)):
                yield (v,)
                yield x, v
                yield (x, x), v
    for p in range(2, 5 if wide else 4):
        high = power(y, p, x)
        for t in range(1, 3):
            low = power(y, t, y)
            for w in ((high, low), (low, high)):
                yield (w,)
                yield w, (x, y)
                for u in range(1, 4 if wide else 3):
                    bridge = (power(x, u, y), x)
                    yield bridge, w
                    yield bridge, w, (power(y, p+u, x), y)
    yield ((y, (x, y)),)


def check_case(args, counts):
    e = Nested(args)
    eps, C, R, G, rho = predict(e.body, e.height)
    counts["letters"] += 1
    counts["with_xy" if eps else "without_xy"] += 1
    if rho > 0:
        counts["positive_rise"] += 1
        if rho == C+G == R:
            counts["positive_tie"] += 1
        if rho > R:
            counts["indirect_rise"] += 1
    p = e.n(0)
    t = e.product(e.n(1), p)
    for x in (p, e.n(1), t):
        for y in (p, e.n(1), t):
            e.check_equal(e.product(e.product(p, x), y), e.eval(("x", e.body), x, y), 192)
            counts["root_contractions"] += 1
    for i in range(1, 4):
        for j in range(3):
            check_k(e, i, j, eps, C, R, counts)
    if args == (("y", ("x", "y")),):
        pair = 2, 3
        require(pair in e.info(e.open(e.node("K", 1, 2)))[0] and weight(*pair, eps) > 2)
        counts["E_exception"] += 1
    check_unary(e, eps, C, rho, counts)
    counts["peak_DAG"] = max(counts["peak_DAG"], len(e.nodes))
    e.clear()


def main():
    counts = Counter()
    for args in dict.fromkeys(cases()):
        check_case(args, counts)
    for args in dict.fromkeys(cases(wide=True)):
        e = Nested(args)
        eps, C, _, _, rho = predict(e.body, e.height)
        high_test(e, eps, C, rho, counts)
        counts["high_letters"] += 1
        e.clear()
    src = (Path(__file__).with_name(n) for n in ("nested.py", "diagonal.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
