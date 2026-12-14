"""Two-slot controls with the exceptional double prefix and D opening."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from both import Both, classify, jumps, offsets, variants
from check import require
from ground_pump import read
from lift import Symbolic, ground
from unary_lift import Unary, check_paths, substitute


class TwoStack(Symbolic):
    def product(self, x, y):
        if (self.nodes[x], self.nodes[y]) == (("n", 1), ("n", 0)):
            return self.prefix_many(2, self.node("K", 1, 0))
        return super().product(x, y)

    def open(self, t):
        if self.nodes[t] == ("K", 1, 0):
            z = self.n(0)
            return self.open(self.A(z, self.eval(self.tails[0], z, z)))
        return super().open(t)


class TwoUnary(Unary, TwoStack):
    pass


def symbolic(tails, n, unary, counts):
    g = Both(tails)
    e = TwoUnary(tails) if unary else TwoStack(tails)
    phi = substitute(e, g, n, g.node("K", 2, 1)) if unary else ground(e, g, n)
    d = e.node("K", 1, 0)
    require(e.strip(e.product(e.n(1), e.n(0))) == (2, d))
    require(phi(e.open(d)) == g.open(phi(d)))
    vals = [e.n(0), e.n(1), e.n(2), d, e.prefix(d), e.high(0)]
    for x in vals:
        for y in vals:
            require(phi(e.A(x, y)) == g.A(phi(x), phi(y)))
            require(phi(e.product(x, y)) == g.product(phi(x), phi(y)))
            tag = e.nodes[e.A(x, y)][0]
            if e.nodes[y] == ("n", 0) and e.nodes[x][0] == "n":
                require(tag == "s")
            else:
                require(tag not in ("s", "h", "n"))
            counts["unary_products" if unary else "ground_products"] += 1
    for v in vals:
        raw = e.node("R", 1, v)
        dec = e.open(raw)
        require(g.open(phi(raw)) == g.open(phi(dec)))
        b = e.nodes[dec][-1]
        if not unary and v == e.n(0):
            p, r = e.strip(b)
            require(p == 1 and e.nodes[r][:2] == ("R", 1))
            counts["prefixed_I"] += 1
        else:
            require(e.nodes[b][0] not in ("n", "h", "s"))
            counts["rigid_I"] += 1
    counts["largest_specialization"] = max(counts["largest_specialization"], len(g.nodes))
    phi.cache_clear()
    e.clear()
    g.clear()


def runs(tails, n, counts):
    g = Both(tails)
    f = g.node("K", n, 0)
    first, after = read(g, f, 2*n-2)
    expected = tuple(a for i in range(n-1) for a in g.block(i))
    require(first == expected[:-1]+(None,), tails, first, expected)
    counts["lost_observation"] += 1
    arg = g.eval(tails[0], g.n(n-1), g.n(0))
    require(g.strip(g.product(g.n(n), arg)) == (1, after))
    require(read(g, after, 2*n-2)[0] == expected)
    counts["second_start"] += 1
    # Every large positive operand has the same initial blocks,
    # but the next start and the intervening observation differ.
    for t in (1, 2, 3):
        positive = g.node("K", n, t)
        got, end = read(g, positive, 2*(n+t)-2)
        require(got[:2*n-2] == expected)
        require(end == g.node("K", n-1, t-1))
        counts["positive_start"] += 1
    counts["largest_runs"] = max(counts["largest_runs"], len(g.nodes))
    g.clear()


def examples():
    for size in (2, 3):
        for v in variants(size):
            yield (v,)
    for indices in ((1, 1, 1, 1), (2, 1, 1, 0)):
        a, b, c, d = jumps(*indices)
        yield (((a, b), (c, d)),)


def main():
    counts = Counter()
    ties = []
    for tails in examples():
        counts["slots"] += 1
        e = Both(tails)
        row = offsets(e)[1:]
        e.clear()
        if classify(*row) == "tie":
            ties.append(row)
        symbolic(tails, 3, False, counts)
        symbolic(tails, 3, True, counts)
        for n in (2, 3, 4):
            runs(tails, n, counts)
        check_paths(tails, 3, counts)
    require(len(ties) >= 2, ties)
    src = [Path(__file__).with_name(n) for n in ("two.py", "ground_pump.py", "unary_lift.py",
        "lift.py", "both.py", "nested.py", "diagonal.py", "local.py", "check.py")]
    return {"python": sys.version.split()[0],
            "sources": {p.name: sha256(p.read_bytes()).hexdigest() for p in src},
            "ties_C_A_R_G": ties, "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
