"""Projected paths with numerical operators. Bounded checks, no equality oracle."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
from both import Both, jumps, offsets
from check import h, power, require


class Observe:
    def __init__(self, args):
        super().__init__(args)
        self.log = []

    def token(self, v):
        p, w = self.strip(v)
        tag, *args = self.nodes[w]
        if tag == "layer":
            tag = "J"
        return p, tag, () if tag == "J" else tuple(args if tag in ("n", "K") else args[:-1])

    def walk(self, v, directions):
        for ch in directions:
            row = self.nodes[self.open(v)]
            require(row[0] == "J" and ch in "LR")
            self.log.append((ch, self.token(row[1]), self.token(row[2])))
            v = row[1 if ch == "L" else 2]
        return v


class Eager(Observe, Both):
    pass


class Lazy(Observe, Both):
    """Delay rigid layers with nonstack y. Force the actual body at each visited root."""
    def product(self, a, b):
        tag, m, *_ = self.nodes[a]
        if self.nodes[b][0] != "n":
            if tag == "s":
                p, r = self.strip(a)
                for k in reversed(range(p)):
                    b = self.node("layer", self.prefix_many(k, r), b)
                return self.node("J", r, b)
            if tag == "n" and m > 1:
                for k in reversed(range(1, m)):
                    b = self.node("layer", self.n(k), b)
                return self.prefix(self.node("U", 0, b))
        return super().product(a, b)

    def open(self, a):
        tag, *args = self.nodes[a]
        if tag == "layer":
            w = self.A(*args)
            require(self.nodes[w][0] == "J", self.tails, self.nodes[w])
            return w
        return super().open(a)

    def trace(self, a):
        if self.nodes[a][0] == "layer":
            return self.trace(self.open(a))
        return super().trace(a)


def candidates(t, target, zero, high):
    # List entry (0,t) for a low stack, (1,t) for high plus t, (2,0) for one left.
    if t == target:
        yield ()
    if isinstance(t, str):
        return
    for rest in candidates(t[0], target, zero, high):
        yield ((2, 0),)+rest
    for b, leaf in enumerate((zero, high)):
        u = h(t[0])
        if t[0] == power(zero, u, leaf):
            for rest in candidates(t[1], target, zero, high):
                yield ((b, u),)+rest


def entries(args, r, c, F):
    zero, high = "yx" if F else "xy"
    if not F and not c:
        return [(1, ())]
    target = power(zero, r+1 if F else c, high), zero
    return [(pos, ops) for pos, t in enumerate(args, 2)
            for ops in candidates(t, target, zero, high)]


def spaces(d, pos, ops, c, r, F):
    # Evaluate the differences at i=0. Each large spacing has slope d.
    n = -1 if F else r-c
    q = r-c if F else 0
    g = 0
    for k, t in reversed(ops):
        if k == 1:
            if d*(n+t)+g == d*q-2:
                return "spacing"
            if F and not c:
                return "terminal"
            g = 0
        else:
            g += 1 if k == 2 else d*t
    if F and not c and (pos < 4 or g >= d-1):
        return "terminal"
    return "pass"


def run(e, start, n, counts):
    w = start
    for _ in range(n):
        require(e.nodes[w][0] not in ("n", "s", "K"), e.tails, n, e.nodes[w])
        w = e.walk(w, "L")
    counts["left_steps"] += n
    return w


def enter(e, i, j, f, unary, F, z, counts):
    d = e.d
    if unary and F:
        v = e.node("Z", i-1, z)
        v = e.walk(v, "R"+"L"*(d*i-f))
        if f == 2:
            require(e.walk(v, "L") == z)
            return run(e, e.walk(v, "R"), d*i, counts)
        return e.strip(e.walk(v, "R"))[1]
    if unary:
        v = e.node("U", j, z)
    else:
        v = e.node("K", i, 0) if F else e.node("K", 1, j)
    v = e.walk(v, "L"*(d*(i if F else 1)-f))
    if not F and f == 1:
        return v
    if F and f == 2:
        return run(e, v, d*i, counts)
    v = e.strip(e.walk(v, "R"))[1]
    extra = d if not unary and f == (3 if F else 2) else 0
    return run(e, v, extra, counts)


def replay(e, i, c, r, f, ops, F, counts):
    j = i+r-c
    n = i-1 if F else j
    z = e.node("K", 53, 59)
    for unary in (False, True):
        v = enter(e, i, j, f, unary, F, z, counts)
        target = e.node("Z", i+r-1, z) if unary else e.node("K", i+r, 0)
        for kind, t in ops:
            if kind == 1:
                N = n+t
                if unary:
                    require(e.walk(v, "L") == z, e.tails, i, j, f, e.nodes[v])
                    v = e.walk(v, "R")
                    observed = e.walk(v, "L"*(e.d*(N-1)-1)+"R")
                    require(observed == e.prefix_many(N-2, z), e.tails, N)
                    counts["large_right_turns"] += 1
                else:
                    block = tuple(x for u in range(N) for x in e.block(u))
                    trace = e.trace(v)
                    require(trace[:e.d*N-1] == block[:-1], e.tails, block, trace)
                    require(trace[e.d*N-1] in (None, block[-1]))
                    counts["large_ground_blocks"] += 1
                v = run(e, v, e.d*N, counts)
            elif kind == 0:
                v = run(e, v, e.d*t, counts)
                counts["low_stack"] += 1
            else:
                v = run(e, v, 1, counts)
                counts["append"] += 1
        require(v == target, e.tails, i, j, f, ops, e.nodes[v])
        counts["unary_paths" if unary else "ground_paths"] += 1


def examples():
    x, y = "xy"
    for c, a, r, g in ((1, 1, 1, 1), (1, 1, 2, 2), (2, 1, 1, 0), (2, 2, 1, 1)):
        Eplus, E, Fplus, F = jumps(c, a, r, g)
        for ex, fx in (
            ((y, E), (x, F)),
            ((y, (y, E)), (x, (x, F))),
            ((x, E), (y, F)),
            (((x, x), E), ((y, y), F)),
            (((x, y), E), ((y, x), F)),
            ((E, x), (F, y)),
            (((x, E), (x, x)), ((y, F), (y, y))),
            ((y, ((E, x), y)), (x, ((F, y), x))),
        ):
            for args in ((ex, fx, Eplus, Fplus), (fx, ex, Eplus, Fplus),
                         (Eplus, ex, Fplus, fx), (Eplus, Fplus, fx, ex)):
                yield args, "pass"
        # On d=5 force a gap of d-2 by appending three arguments.
        def extra(t):
            return ((t, x), y), x
        if c == r+1:
            yield ((y, extra(E)), Eplus, Fplus, F), "spacing"
        if c == r:
            yield ((x, extra(F)), Eplus, Fplus, E), "spacing"
        # Turning right behind a nonnumerical operator.
        yield (((y, x), E), F, Eplus, Fplus), "syntax"
    a, e, b, f = jumps(0, 1, 1, 2)
    yield (a, e, b, (y, (f, x))), "pass"
    yield (a, e, b, (x, f)), "terminal"
    yield (a, f, b, e), "terminal"


def main():
    counts, large = Counter(), Counter()
    for args, expected in examples():
        e = Eager(args)
        lazy = Lazy(args)
        eps, c, a, r, g = offsets(e)
        require(eps and r > 0 and a == c+g-r > 0, args, c, a, r, g)
        verdict = "pass"
        for F in (False, True):
            options = entries(args, r, c, F)
            if not options:
                verdict = "syntax"
                continue
            require(len(options) == 1, args, F, options)
            f, ops = options[0]
            order = spaces(e.d, f, ops, c, r, F)
            if order != "pass":
                verdict = order
            if f == 2:
                counts["second_position"] += 1
            for i in (3, 4):
                replay(e, i, c, r, f, ops, F, counts)
                replay(lazy, i, c, r, f, ops, F, Counter())
            require(e.log == lazy.log, args, F)
            counts["matching_steps"] += len(e.log)
            e.log.clear()
            lazy.log.clear()
            for i in (5, 15, 22):
                replay(lazy, i, c, r, f, ops, F, large)
            lazy.log.clear()
        require(verdict == expected, args, verdict, expected)
        counts[verdict] += 1
        counts["letters"] += 1
        counts["peak_DAG"] = max(counts["peak_DAG"], len(e.nodes))
        large["peak_DAG"] = max(large["peak_DAG"], len(lazy.nodes))
        e.clear()
        lazy.clear()
    src = (Path(__file__).with_name(n) for n in ("spacing.py", "both.py", "nested.py",
                                                "diagonal.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts, "delayed": large}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
