"""Second pure Y. Verify the prescribed paths with actual values and prefix counts."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
from check import h, power, require, rises, subtrees, trees
from diagonal import Comb, test_k


def arguments(args, selected):
    for position, arg in enumerate(args, 2):
        if selected in set(subtrees(arg)):
            return position, arg
    raise AssertionError((args, selected))


class Route:
    def __init__(self, e, m, rise, z, counts):
        self.e, self.m, self.z, self.counts = e, m, z, counts
        self.dest = e.node("Z", m+rise, z)
        self.hole = e.first(z)
        self.top = e.node("Z", m, z)
        self.cur = self.top

    def expect(self, v):
        e = self.e
        require(e.strip(self.cur)[1] == e.strip(v)[1],
                e.tails, self.m, e.nodes[self.cur], e.nodes[v])

    def steps(self, word):
        e = self.e
        for ch in word:
            cur = e.strip(self.cur)[1]
            tag, a, b = e.nodes[cur]
            require(tag not in ("S", "K"), e.tails, self.m, ch, tag)
            require(cur == self.top or tag != "Z" or a < self.m, e.tails, self.m, tag, a)
            _, left, right = e.nodes[e.open(cur)]
            if cur != self.top:
                self.inspect(left, right)
            self.cur = left if ch == "L" else right
            self.counts["route_steps"] += 1

    def inspect(self, left, right):
        e = self.e
        d0 = (e.d+e.height+h(e.tails[0])+5)**3
        if left == self.z:
            self.counts["left_parameter"] += 1
            return
        require(e.first(left) == self.hole, e.tails, self.m, "left", e.nodes[left])
        if e.nodes[right][0] in ("n", "s"):
            self.counts["nonrigid_right"] += 1
            return
        t = len(e.trace(right))
        if e.first(right) != self.hole:
            require(t <= d0, e.tails, t)
            self.counts["ground_right"] += 1
            return
        s = len(e.trace(left))
        require(t <= s+(e.d+1)*d0, e.tails, self.m, s, t)
        self.counts["two_lengths"] += 1
        self.counts["greatest_gap"] = max(self.counts["greatest_gap"], t-s)

    def enter(self, x, y, selected):
        e = self.e
        position, tree = arguments(e.tails, selected)
        require(position > 2, e.tails, selected)
        self.expect(e.A(x, y))
        self.steps("L"*(e.d-position)+"R")
        self.expect(e.eval(tree, x, y))
        while tree != selected:
            op, arg = tree
            a = e.eval(op, x, y)
            kind, *indices = e.nodes[a]
            if selected in set(subtrees(op)):
                require(kind != "n", tree, a)
                self.steps("L")
                tree = op
            else:
                if kind == "n":
                    self.steps("L"*(indices[0]*e.d))
                else:
                    self.steps("R" + "L"*(e.strip(a)[0]*e.d))
                tree = arg
            self.expect(e.eval(tree, x, y))

    def follow(self, upward):
        e, m = self.e, self.m
        a = e.prefix_many(m, self.z)
        u = h(e.tails[0])
        p = e.n(0)
        self.steps("R"+"L"*(e.d*m))
        self.expect(e.A(a, p))
        rise = e.nodes[self.dest][1]-m
        if upward:
            self.steps("L"*(e.d-2)+"R"+"L"*(e.d*m))
            self.expect(e.A(a, e.n(u)))
            self.steps("L"*(e.d-1))
            for j in range(u, 0, -1):
                self.expect(e.product(e.n(j), a))
                self.steps("L"*(e.d*(j-1)))
                selected = ("x", "y") if j > 1 else (power("x", rise+1, "y"), "x")
                self.enter(e.n(j-1), a, selected)
                self.counts["H_layers_selected"] += 1
            self.counts["C_paths"] += 1
        else:
            self.enter(a, p, (power("y", rise+1, "x"), "y"))
            self.counts["R_paths"] += 1
        require(e.strip(self.cur)[1] == self.dest, e.tails, m, upward, e.nodes[self.cur])


def prefix_trace(e, v):
    values = []
    while e.nodes[v][0] != "K":
        _, v, r = e.nodes[e.open(v)]
        values.append(None if e.nodes[r][0] == "n" else e.strip(r)[0])
    return v, values


def capture_nonprincipal(e, v, hole, visited, counts):
    if v in visited:
        return
    visited.add(v)
    kind, *args = e.nodes[v]
    if kind in ("K", "n"):
        return
    if kind != "s" and hole in e.info(v)[0] and e.first(v) != hole:
        counts["nonprincipal_subterms"] += 1
    for w in (args if kind == "J" else args[-1:]):
        capture_nonprincipal(e, w, hole, visited, counts)


def run_case(args, counts):
    e = Comb(args)
    u = h(args[0])
    C, _, _, _, R = rises(args)
    rise = max(C-1, R)
    H = e.d+e.height+2
    p = e.n(0)
    t = e.product(e.n(1), p)
    counts["letters"] += 1
    if rise:
        counts["positive_rise"] += 1
        if C-1 == R:
            counts["both_maxima"] += 1
    for x in (p, e.n(1), t):
        for y in (p, e.n(1), t):
            e.check_equal(e.product(e.product(p, x), y), e.eval(("x", e.body), x, y), 96)
            counts["root_contractions"] += 1
    for i in range(1, 4):
        for j in range(3):
            test_k(e, i, j, R, counts)
            support = e.info(e.open(e.node("K", i, j)))[0]
            if not j and i > 1:
                require((i, u) in support, args, i, u)
                counts["small_minimum"] += 1
            if j and i == 1:
                require(max(l for l, q in support if not q) == j+C, args, support, j, C)
                counts["E_maximum"] += 1
    if C > 1:
        # Follow actual literal supports. Use an index just above the strip width.
        k = u+2
        path = [(k, 0), (k, u)] + [(i, k-1) for i in range(u, 0, -1)] + [(k-1+C, 0)]
        for left, right in zip(path, path[1:]):
            support = e.info(e.open(e.node("K", *left)))[0]
            require(right in support, args, left, right, support)
        counts["indirect_F"] += 1
    hole = (29, 31)
    z = e.node("K", *hole)
    visited, safe = set(), set()
    for sym in ("Q", "S", "Z"):
        for m in range(0 if sym == "Q" else 1, 4):
            w = e.open(e.node(sym, m, z))
            require(e.nodes[w][:2] == ("J", z), args, sym, m)
            support, _, zmax = e.info(w)
            require(hole in support and
                    all(i == j <= max(m, e.height) for i, j in support-{hole}), support, args)
            require(zmax <= max(H, m+rise if sym == "Z" else 0), sym, m, zmax, args)
            if sym == "S":
                require(e.smax(w) <= m and not zmax and support == {hole}, args, m)
            e.safety(w, counts, safe)
            capture_nonprincipal(e, w, hole, visited, counts)
            counts["unary_rules"] += 1
            if sym == "Z":
                r, seq = prefix_trace(e, e.nodes[w][2])
                require(r == z and len(seq) == e.d*(m+1)-1, args, m, seq)
                require(seq[e.d-1:e.d*m:e.d] == list(range(m)), args, m, seq)
                counts["prefix_counts"] += m
                if C > 1:
                    Route(e, m, C-1, z, counts).follow(True)
                if R:
                    Route(e, m, R, z, counts).follow(False)
    counts["peak_DAG"] = max(counts["peak_DAG"], len(e.nodes))
    for op in (e.block, e.trace, e.open, e.A, e.product, e.info, e.smax, e.first):
        op.cache_clear()
    e.by_node.clear()
    e.nodes.clear()


def cases():
    for u in range(1, 4):
        second = power("y", u, "y")
        yield (second,)
        for size in range(1, 5):
            for v in trees(size):
                yield second, v
        for c in (2, 3):
            up = (power("x", c, "y"), "x")
            down = (power("y", c, "x"), "y")
            yield second, up, down
            yield second, (("y", "x"), up), ("x", "x")
            yield second, ("y", (up, "x")), (("y", "x"), down)
            yield second, ("x", "x"), ("y", down)
            yield second, ("y", "y"), ("x", (down, "y"))


def main():
    counts = Counter()
    for args in cases():
        run_case(args, counts)
    names = ("second_comb.py", "diagonal.py", "check.py", "local.py")
    src = (Path(__file__).with_name(n) for n in names)
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
