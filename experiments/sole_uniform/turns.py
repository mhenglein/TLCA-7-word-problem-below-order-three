"""Test arbitrary turns by tracing both products from their actual entrances."""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import hashlib
import json
import sys
from both import jumps, offsets
from check import h, power, require, subtrees
from spacing import Lazy, entries, examples


@dataclass(frozen=True)
class Row:
    number: int | None
    prefixes: tuple = (0, 0)
    start: tuple | None = None


def shift(row, steps):
    if row.start:
        a, *data = row.start
        return (a+steps, *data)


def table(zero, n, d):
    @cache
    def visit(t):
        if isinstance(t, str):
            return Row(0 if t == zero else n)
        l, r = map(visit, t)
        a, b = l.number, r.number
        if a is None:
            return Row(None, start=shift(l, 1))
        if not a:
            if b is None:
                return Row(None, tuple(k+1 for k in r.prefixes), r.start)
            return Row(b+1)
        prefixes = (1, int(a < n))
        if a >= n:
            start = (0, "H", a, t[1]) if b is None else (0, "K", a, b)
        elif b is None:
            start = shift(r, d*a)
        elif b >= n:
            start = (d*a-1, "K", b, a-1)
        else:
            start = None
        return Row(None, prefixes, start)

    return visit


def routes(t, target):
    if t == target:
        yield ()
    elif isinstance(t, tuple):
        for b, child in enumerate(t):
            for sub in routes(child, target):
                yield ((t, b),)+sub


def decide(route, f, tab, n, d, i, j, c, F):
    def hits(mark):
        if not mark:
            return False
        _, kind, N, tail = mark
        if kind == "K":
            return F and (N, tail) == (j, 0)
        after = tab(tail).start
        if F and j != i:
            return False
        return bool(after and d*N+after[0] == d*i-2)

    l = d-1 if f in (2, 3) else 0
    for t, b in route:
        if not b:
            l = min(d-1, l+1)
            continue
        w = tab(t[0])
        if w.number is None:
            if F and hits(w.start) and w.start[0]+1 <= d-1 <= l+w.start[0]+1:
                return "other_branch"
            l = d-1 if max(w.prefixes) else 0
        elif w.number:
            if w.number >= n and (not F or l == d-1) and hits(tab(t).start):
                return "on_route"
            l = d-1
    if F and not c and l == d-1:
        return "terminal"
    return "pass"


def values(e, x, y):
    @cache
    def visit(t):
        if isinstance(t, str):
            return x if t == "x" else y
        if t == ("y", "y"):
            p, w = e.strip(y)
            if p:
                return e.node("S", p, w)
        return e.product(*map(visit, t))
    return visit


def children(e, w):
    tag, left, right = e.nodes[e.open(w)]
    require(tag == "J")
    return left, right


def length(e, w):
    _, w = e.strip(w)
    for k in range(5000):
        if e.nodes[w][0] == "K":
            return k, w
        w = children(e, w)[0]
    raise RuntimeError("left length unknown within 5,000 steps")


def witness(e, w, n, z, sums):
    l, right = children(e, w)
    require(l == z, e.tails, n, e.nodes[l])
    r = e.walk(right, "L"*(e.d*(n-1)-1)+"R")
    require(r == e.prefix_many(n-2, z), e.tails, n, e.nodes[r])
    sums["prefix_witnesses"] += 1
    return right


def inspect_row(e, t, tab, val, n, unary, z, sums):
    row, d = tab(t), e.d
    p, w = e.strip(val(t))
    if row.number is not None:
        if unary and row.number >= n:
            require((p, w) == (row.number, z))
        else:
            require(e.nodes[w] == ("n", row.number))
        return
    require(row.prefixes[unary] == p, t, p, row, e.nodes[w])
    sums["stars"] += 1
    if not row.start:
        a, b = length(e, w)
        require(a <= h(t)*(1+d*e.height) and b != z)
        sums["fixed_ends"] += 1
        return
    g, kind, N, v = row.start
    for _ in range(g):
        w, r = children(e, w)
        if unary and e.nodes[r][0] not in ("n", "s"):
            require(length(e, r)[0] <= 5*(e.height+2)*(1+d*(e.height+2)))
            sums["short_children"] += 1
    if not unary:
        if kind == "K":
            require(e.nodes[w] == ("K", N, v), t, row, e.nodes[w])
            if 0 < v < n:
                later = e.walk(w, "L"*(d*(N+v)-2))
                require(e.nodes[later] == ("K", N-1, v-1))
                p0 = e.walk(later, "L"*(d*(N+v-2)-2+d-1)+"R")
                require(p0 == e.n(0))
                sums["third_zeros"] += 1
        else:
            require(e.walk(w, "L"*(d*N)) == e.strip(val(v))[1])
        return
    a = witness(e, w, N, z, sums)
    if kind == "H":
        require(e.walk(a, "L"*(d*N)) == e.strip(val(v))[1])
    elif v >= n:
        witness(e, e.walk(a, "L"*(d*N-1)), v, z, sums)
        sums["high_pairs"] += 1
    elif v:
        last = e.walk(a, "L"*(d*(N+v)-2))
        right = witness(e, last, N-1, z, sums)
        require(length(e, right) == (d*(N+v-2)-1, z))
        sums["shorter_returns"] += 1
    else:
        require(e.nodes[w] == ("Z", N-1, z))
        witness(e, e.walk(a, "L"*(d*N-2)), N, z, sums)
        sums["zero_pairs"] += 1


def contender(e, w, i, j, F, unary, z):
    """A necessary comparison on the sampled walk, without the syntax table."""
    q, d = (j if F else i), e.d
    if F:
        for _ in range(d-1):
            if unary and (w == z or e.nodes[w][0] == "K"):
                return False
            w = children(e, w)[0]
    if q > i:
        return w == (e.node("Z", q-1, z) if unary else e.node("K", q, 0))
    if unary:
        for _ in range(2):
            if w == z or e.nodes[w][0] == "K":
                return False
            left, a = children(e, w)
            if left != z or e.nodes[a][0] in ("n", "s"):
                return False
            for k in range(d*q-2):
                if a == z or e.nodes[a][0] == "K":
                    return False
                a, r = children(e, a)
                if k == d*(q-1)-1 and r != e.prefix_many(q-2, z):
                    return False
            w = a
        return True
    for k in range(d*q-2+d*(q-1)):
        w, r = children(e, w)
        for t in (0, d*q-2):
            if k-t == d-1 and r != e.n(0):
                return False
            if d <= k-t < d*(q-1) and r == e.n(0):
                return False
    return True


def replay(e, f, route, val, tab, i, j, n, F, unary, z, goal, verdict, sums):
    d = e.d
    points = []
    root = (e.node("Z", i-1, z) if F else e.node("U", j, z)) if unary else (
        e.node("K", i, 0) if F else e.node("K", 1, j))
    if unary and F:
        root = e.walk(root, "R")
    w = e.walk(root, "L"*(d*(i if F else 1)-f))
    if f == 1:
        require(w == goal)
        return

    def advance(w, k):
        for _ in range(k):
            points.append(w)
            w = children(e, w)[0]
        return w

    if F and f == 2:
        w = advance(e.walk(w, "R") if unary else w, d*i)
    else:
        w = e.strip(e.walk(w, "R"))[1]
        if not unary and f == (3 if F else 2):
            w = advance(w, d)
    require(w == e.strip(val(e.tails[f-2]))[1])
    for t, b in route:
        op = tab(t[0])
        if not b:
            w = advance(w, 1)
        elif op.number is None:
            points.append(w)
            w = advance(e.strip(e.walk(w, "R"))[1], d*op.prefixes[unary])
            sums["arbitrary_rights"] += 1
        else:
            if op.number >= n and unary:
                points.append(w)
                w = e.walk(w, "R")
            w = advance(w, d*op.number)
        require(w == e.strip(val(t[b]))[1], t, i, F, unary, e.nodes[w])
    require(w == goal)
    sums["paths"] += 1
    for a in points:
        require(a != z and e.nodes[a][0] not in ("K", "s", "n"))
        if contender(e, a, i, j, F, unary, z):
            require(verdict != "pass", e.tails, i, j, f, route, unary, e.nodes[a])
            sums["surviving_positions"] += 1
        sums["positions"] += 1


def cases():
    x, y = "xy"
    for args, _ in examples():
        yield args
    for t in ((1, 1, 1, 1), (1, 1, 2, 2), (2, 1, 1, 0), (3, 1, 1, -1),
              (2, 2, 1, 1), (0, 1, 1, 2)):
        a, b, g, f = jumps(*t)
        for u, v in (((y, x), (x, y)), ((x, y), (y, x)),
                     ((y, y), (x, x)), (((x, x), y), ((y, y), x)),
                     ((y, (x, x)), (x, (y, y))),
                     ((y, power(x, 2, x)), (x, power(y, 2, y))),
                     ((x, (y, (x, x))), (y, (x, (y, y)))),
                     (((y, x), y), ((x, y), x)),
                     (((x, y), (y, x)), ((y, x), (x, y)))):
            ex, fx = (u, b), (v, f)
            yield ex, fx, a, g
            yield fx, ex, a, g
            yield a, g, (v, fx), (u, ex)
        c, _, r, _ = t
        if 0 < c <= r+1:
            lesser = power(y, r+1-c, x), y
            yield (lesser, f), b, a, g
            yield a, g, b, (lesser, f)
        if c == r:
            yield (x, (((f, y), x), y)), b, a, g
        if c == r+1:
            yield (y, (((b, x), y), x)), f, a, g


def run(args, i, sums):
    e = Lazy(args)
    eps, c, a, r, g = offsets(e)
    if not (eps and r > 0 and a == c+g-r > 0):
        e.clear()
        return "outside"
    z = e.node("K", 53, 59)
    j = i+r-c
    verdicts = []
    for F in (False, True):
        n = i-1 if F else j
        require(n > e.height+2)
        zero, high = "yx" if F else "xy"
        tab = table(zero, n, e.d)
        target = power(zero, r+1 if F else c, high), zero
        choices = [(pos, route) for pos, t in enumerate(args, 2) for route in routes(t, target)]
        if not F and not c:
            choices = [(1, ())]
        require(choices, args)
        row = [decide(route, f, tab, n, e.d, i, j, c, F) for f, route in choices]
        if "pass" not in row:
            verdicts.append(row[0])
        for unary in (False, True):
            high_value = e.prefix_many(n, z) if unary else e.n(n)
            val = values(e, high_value, e.n(0)) if F else values(e, e.n(0), high_value)
            for u in dict.fromkeys(v for t in args for v in subtrees(t)):
                inspect_row(e, u, tab, val, n, unary, z, sums)
            goal = e.node("Z", i+r-1, z) if unary else e.node("K", i+r, 0)
            for (f, route), verdict in zip(choices, row):
                replay(e, f, route, val, tab, i, j, n, F, unary, z, goal, verdict, sums)
            e.log.clear()
    sums["peak_DAG"] = max(sums["peak_DAG"], len(e.nodes))
    e.clear()
    if verdicts:
        return verdicts[0]
    if not c:
        return "pass_zero"
    return "pass_numeric" if all(entries(args, r, c, F) for F in (False, True)) else "pass_other"


def main():
    sums, tests = Counter(), Counter()
    for args in dict.fromkeys(cases()):
        v = run(args, 16, sums)
        require(run(args, 24, sums) == v)
        tests[v] += 1
    src = (Path(__file__).with_name(n) for n in ("turns.py", "spacing.py", "both.py",
                                                "nested.py", "diagonal.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": sums, "letters": tests}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
